"""Build an offline index of the proof repository snapshot (read-only; nothing is executed).
Usage: build_index.py REPO_ROOT OUT_JSON"""
import sys, json, os, re

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
root, out_path = sys.argv[1], sys.argv[2]
cuts_dir = os.path.join(root, "lean", "Conjectures", "Cuts")
gold_dir = os.path.join(root, "lean", "Conjectures", "Goldbach")


def read(p):
    with open(p, encoding="utf-8", errors="replace") as f:
        return f.read()


def strip_comments(text):
    """Remove -- line comments and /-! ... -/ or /-- ... -/ block comments, crudely."""
    text = re.sub(r"/-(?:!|-)?(?s:.*?)-/", " ", text)
    return "\n".join(line.split("--", 1)[0] if "--" in line and "http" not in line.split("--", 1)[0][-10:] else line for line in text.split("\n"))


THEOREM = re.compile(r"^(?:@\[[^\]]*\]\s+)?(?:private |protected |noncomputable |nonrec )*theorem\s+([A-Za-z_][A-Za-z0-9_.']*)", re.M)
CHILD_ZH = re.compile(r"^--\s*child\s*(\d+)\s*zh:\s*(.*)$", re.M)
CHILD_EN = re.compile(r"^--\s*child\s*(\d+)\s*en:\s*(.*)$", re.M)


def split_stmt_proof(s):
    """Split a declaration body into (statement, proof) at the first depth-0 `:=` that ends its line or starts a `by` block."""
    depth, i, n = 0, 0, len(s)
    while i < n - 1:
        c = s[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth = max(0, depth - 1)
        elif c == ":" and s[i + 1] == "=" and depth == 0:
            k = i + 2
            while k < n and s[k] in " \t":
                k += 1
            if k < n and s[k] == "\n":
                return s[:i].rstrip(), s[k:]
            if s.startswith("by", k) and (k + 2 >= n or s[k + 2] in " \n\t"):
                return s[:i].rstrip(), s[k:]
        i += 1
    return s.strip(), ""


def split_binders_and_conclusion(type_text):
    """Split `    (h₁ : A)\n    (h₂ : B) :\n    C := by` into premises [A, B] and conclusion C (source text)."""
    type_text = type_text.strip()
    body = re.split(r":=\s*(by\b|$)", type_text, maxsplit=1)[0].strip()
    premises, rest = [], body
    # peel leading parenthesised explicit binders (h₁ : T)
    while True:
        rest = rest.lstrip()
        if not rest.startswith("("):
            break
        depth, i = 0, 0
        while i < len(rest):
            c = rest[i]
            if c == "(":
                depth += 1
            elif c == ")":
                depth -= 1
                if depth == 0:
                    break
            i += 1
        binder = rest[1:i].strip()
        rest = rest[i + 1:]
        m = re.match(r"^([^\s:]+)\s*:\s*(.*)$", binder, re.S)
        if not m:
            premises.append(("?", binder))
        else:
            premises.append((m.group(1), m.group(2).strip()))
    rest = rest.lstrip()
    if rest.startswith(":"):
        rest = rest[1:].strip()
    conclusion = rest.strip()
    if conclusion.startswith("(") and conclusion.endswith(")"):
        inner = conclusion[1:-1]
        depth, ok = 0, True
        for c in inner:
            if c == "(":
                depth += 1
            elif c == ")":
                depth -= 1
                if depth < 0:
                    ok = False
                    break
        if ok and depth == 0:
            conclusion = inner.strip()
    return premises, conclusion


index = {"cuts": [], "tasks": [], "goldbach": []}
for name in sorted(os.listdir(cuts_dir)):
    if not name.endswith(".lean"):
        continue
    text = read(os.path.join(cuts_dir, name))
    stem = name[:-5]
    kind = "Cut" if stem.startswith("Cut") else "Task" if stem.startswith("Task") else "Refut"
    hexid = stem[4:] if kind != "Refut" else stem[5:]
    imports = re.findall(r"^import\s+(\S+)", text, re.M)
    if kind == "Task":
        m = re.search(r"^theorem\s+(Conjectures\.Cuts\.Task" + re.escape(hexid) + r")\b\s*:?", text, re.M)
        if m is None:
            m = re.search(r"^theorem\s+(\S+)", text, re.M)
        stmt, proof = (split_stmt_proof(text[m.end():]) if m else ("", ""))
        stmt = re.sub(r"\s+", " ", stmt).strip()
        index["tasks"].append({"hex": hexid, "module": m.group(1) if m else None, "statement": stmt,
                               "proof_lines": proof.count("\n"), "imports": imports,
                               "parsed": bool(m) and bool(proof)})
        continue
    m = re.search(r"^theorem\s+(\S+)(.*?):=\s*by", text, re.M | re.S)
    if not m:
        continue
    premises, conclusion = split_binders_and_conclusion(m.group(2))
    zh = {int(a): b.strip() for a, b in CHILD_ZH.findall(text)}
    en = {int(a): b.strip() for a, b in CHILD_EN.findall(text)}
    body = text[m.end():]
    index["cuts"].append({"hex": hexid, "module": m.group(1), "kind": kind,
                          "premises": [{"binder": b, "text": re.sub(r"\s+", " ", t)} for b, t in premises],
                          "conclusion": re.sub(r"\s+", " ", conclusion),
                          "child_zh": {str(k): v for k, v in zh.items()}, "child_en": {str(k): v for k, v in en.items()},
                          "proof_lines": body.count("\n"), "imports": imports})

for dirpath, _, files in os.walk(gold_dir):
    for fn in sorted(files):
        if not fn.endswith(".lean"):
            continue
        p = os.path.join(dirpath, fn)
        text = read(p)
        mod = os.path.relpath(p, os.path.join(root, "lean")).replace("\\", ".")[:-5]
        imports = re.findall(r"^import\s+(\S+)", text, re.M)
        names = THEOREM.findall(text)
        thms = []
        for m in THEOREM.finditer(text):
            start = m.start()
            chunk = text[start:start + 1500]
            decl = re.split(r":=\s*", chunk, maxsplit=1)
            sig = re.sub(r"\s+", " ", decl[0]).strip()
            thms.append({"name": m.group(1), "signature": sig[:700]})
        index["goldbach"].append({"module": mod, "file": os.path.relpath(p, root), "imports": imports,
                                  "theorems": thms, "chars": len(text)})

with open(out_path, "w", encoding="utf-8") as f:
    json.dump(index, f, ensure_ascii=False)
print("cuts: %d | tasks: %d | goldbach modules: %d (theorems: %d)" % (
    len(index["cuts"]), len(index["tasks"]), len(index["goldbach"]), sum(len(g["theorems"]) for g in index["goldbach"])))
