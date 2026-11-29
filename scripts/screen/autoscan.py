"""Try a cascade of Lean automation tactics on every open task statement.

    python autoscan.py gen  DETAILS_DIR OUT_DIR [PER_FILE]      -> Lean files + manifest.json
    python autoscan.py parse MANIFEST_JSON LOG_FILE...          -> per-task verdict table

Each generated file holds PER_FILE declarations of the form

    set_option maxHeartbeats 600000 in
    example : <frozen statement> := by
      first
      | exact?
      | omega
      | norm_num
      | simp
      | fun_prop
      | positivity
      | aesop
      | decide            (only when the statement has no ℝ)

`exact?` searches the whole imported environment (Mathlib when the file imports only Mathlib,
plus whatever project modules the scan file imports).  A declaration is SOLVED when the Lean
output contains no `error` inside its line range.  STMT_ERROR means the statement itself did not
elaborate (the proof was never attempted).  Nothing here is a formal proof for the desk: the
guard forbids some of these tactics, and every hit has to be written up and verified properly.
"""
import sys, json, os, re, glob

sys.stdout.reconfigure(encoding="utf-8", errors="replace")

HEADER = "import Mathlib\nimport ResearchSupport.Defs\nopen scoped BigOperators\n\n"
TAIL = ("  first\n| exact?\n| omega\n| norm_num\n| simp\n| fun_prop\n| positivity\n| aesop\n"
        "| decide\n")


def split_top(text, sep=","):
    """Split on `sep` at bracket depth 0 (used only for diagnostics)."""
    out, depth, cur = [], 0, []
    for c in text:
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        if c == sep and depth == 0:
            out.append("".join(cur)); cur = []
        else:
            cur.append(c)
    out.append("".join(cur))
    return out


def gen(details_dir, out_dir, per_file, tactics=None, max_len=None):
    """tactics: comma-separated cascade (default: the full TAIL); max_len: skip long statements."""
    os.makedirs(out_dir, exist_ok=True)
    tail = TAIL
    if tactics:
        tail = "  first\n" + "\n".join("| " + t.strip() for t in tactics.split(",") if t.strip()) + "\n"
    rows = []
    for p in sorted(glob.glob(os.path.join(details_dir, "*.json"))):
        d = json.load(open(p, encoding="utf-8"))
        if d.get("proved") or d.get("claims_closed") or d.get("resolved"):
            continue
        if max_len and len(d["statement"]) > max_len:
            continue
        rows.append((d["id"], d["statement"]))
    manifest = []
    for k in range(0, len(rows), per_file):
        chunk = rows[k:k + per_file]
        name = f"Conjectures.Cuts.ScanTmp{k // per_file:03d}"
        lines = HEADER.splitlines(keepends=True)
        entries = []
        for tid, stmt in chunk:
            start = len(lines) + 1
            body = " ".join(stmt.split())
            if body.startswith("by "):      # statements stored as `by classical … exact P`
                body = "(" + body + ")"
            has_real = re.search(r"ℝ|Real\.", body) is not None
            if has_real:
                tail = tail.replace("| decide\n", "")
            lines.append("set_option maxHeartbeats 400000 in\n")
            lines.append("example : " + body + " := by\n")
            lines.append(tail.replace("\n|", "\n  |"))
            end = len(lines)
            entries.append({"id": tid, "start": start, "end": end})
        fname = name.split(".")[-1] + ".lean"
        with open(os.path.join(out_dir, fname), "w", encoding="utf-8", newline="\n") as f:
            f.write("".join(lines))
        manifest.append({"module": name, "file": fname, "entries": entries})
    json.dump(manifest, open(os.path.join(out_dir, "manifest.json"), "w", encoding="utf-8"),
              ensure_ascii=False, indent=1)
    print(f"{len(rows)} statements -> {len(manifest)} files in {out_dir}")


def parse(manifest_path, logs):
    rng = {}
    for m in json.load(open(manifest_path, encoding="utf-8")):
        for e in m["entries"]:
            rng[e["id"]] = (m["file"], e["start"], e["end"])
    errs = {}
    # `lake build` prints `error: FILE:L:C: msg` (also accepts the plain `FILE:L:C: error: msg`).
    pat = re.compile(r"^(?:(.*?\.lean):(\d+):(\d+): error: |error: (.*?\.lean):(\d+):(\d+): )(.*)$")
    for lp in logs:
        for line in open(lp, encoding="utf-8", errors="replace"):
            mm = pat.match(line.rstrip())
            if not mm:
                continue
            f = os.path.basename(mm.group(1) or mm.group(4))
            ln = int(mm.group(2) or mm.group(5))
            errs.setdefault(f, []).append((ln, mm.group(6)))
    res = {}
    for tid, (f, s, e) in rng.items():
        el = [(ln, msg) for ln, msg in errs.get(f, []) if s <= ln <= e]
        if not el:
            res[tid] = ("SOLVED", "")
            continue
        stmt_lines = (s + 1, s + 1)  # the `example : ... := by` line
        on_stmt = [m for ln, m in el if ln in stmt_lines and ("unsolved" not in m and "sorry" not in m)]
        if on_stmt:
            res[tid] = ("STMT_ERROR", on_stmt[0][:200])
        else:
            res[tid] = ("FAILED", el[0][1][:120])
    return res


if __name__ == "__main__":
    if sys.argv[1] == "gen":
        per_file = int(sys.argv[4]) if len(sys.argv) > 4 else 12
        tactics = sys.argv[5] if len(sys.argv) > 5 else None
        max_len = int(sys.argv[6]) if len(sys.argv) > 6 else None
        gen(sys.argv[2], sys.argv[3], per_file, tactics, max_len)
    else:
        res = parse(sys.argv[2], sys.argv[3:])
        import collections
        print(collections.Counter(v[0] for v in res.values()))
        for tid, (st, msg) in sorted(res.items()):
            if st != "FAILED":
                print(f"{st:10s} {tid}  {msg}")
        json.dump(res, open(os.path.join(os.path.dirname(sys.argv[2]), "verdicts.json"), "w",
                            encoding="utf-8"), ensure_ascii=False, indent=1)
