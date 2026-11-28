"""Screen claimable Goldbach tasks. Read-only.
Usage: screen.py DETAILS_DIR INDEX_JSON GAPS_JSON REPO_ROOT OUT_JSON"""
import sys, json, os, re, glob, collections, math

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
details_dir, idx_path, gaps_path, repo_root, out_json = sys.argv[1:6]

D = {}
for p in glob.glob(os.path.join(details_dir, "*.json")):
    try:
        d = json.load(open(p, encoding="utf-8"))
        D[d["id"]] = d
    except Exception:
        pass
idx = json.load(open(idx_path, encoding="utf-8"))
gaps = {g["id"]: g for g in json.load(open(gaps_path, encoding="utf-8"))["gaps"]}
task_hexes = {t["hex"] for t in idx["tasks"]}
cuts = [c for c in idx["cuts"] if c["kind"] == "Cut"]

TOK = re.compile(r"[A-Za-z_][A-Za-z0-9_.'!?]*|[0-9]+|[^\sA-Za-z0-9_]")
NOISE = set("( ) { } , :".split())
SINGLE = re.compile(r"^[a-zA-Z](?:\d+)?$")
HEAVY = ("Real.", "∑", "∫", "ℂ", "Complex", "RiemannHypothesis", "ζ", "exp", "log", "Polynomial", "ZMod",
         "DirichletCharacter", "vonMangoldt", "ArithmeticFunction", "⌊", "⌈", "cos", "sin", "π", "sqrt", "factorial",
         "Analytic", "Deriv", "ContDiff", "Measurable", "Measure", "Series", "filter", "atTop", "Tendsto", "O(", "o!", "θ", "Λ", "χ")


def toks(s):
    return collections.Counter(t for t in TOK.findall(s) if t not in NOISE and not SINGLE.match(t))


def sim(a, b):
    if not a or not b:
        return 0.0
    return sum((a & b).values()) / min(sum(a.values()), sum(b.values()))


def norm_ws(s):
    return re.sub(r"\s+", " ", s or "").strip()


# ---- cut files: premise tokens and which binders the proof uses
prem_all = []           # flat list of premises for best-match lookup
cut_info = {}
for c in cuts:
    path = os.path.join(repo_root, "lean", "Conjectures", "Cuts", "Cut%s.lean" % c["hex"])
    text = open(path, encoding="utf-8", errors="replace").read() if os.path.isfile(path) else ""
    used = {}
    for p in c["premises"]:
        b = p["binder"]
        used[b] = len(re.findall(r"(?<![A-Za-z0-9_'])" + re.escape(b) + r"(?![A-Za-z0-9_'])", text)) >= 2
    cut_info[c["hex"]] = {"used": used, "concl_toks": toks(c["conclusion"])}
    for i, p in enumerate(c["premises"], 1):
        prem_all.append((c["hex"], i, p["binder"], p["text"], toks(p["text"])))

cut_concl_toks = [cut_info[h]["concl_toks"] for h in cut_info]


def parent_proved(pid):
    if not pid:
        return None
    m = re.match(r"L-goldbach-cut-([0-9a-f]{24})$", pid)
    if m:
        return m.group(1) in task_hexes
    g = gaps.get(pid)
    if g:
        return os.path.isfile(os.path.join(repo_root, *g["file"].split("/")))
    return None


# ---- verified library for near-identical statements
lib = []  # (label, tokens)
for t in idx["tasks"]:
    lib.append(("Task" + t["hex"], toks(t["statement"])))
for g in idx["goldbach"]:
    for th in g["theorems"]:
        sig = th["signature"]
        lib.append((g["module"].replace("Conjectures.Goldbach.", "") + "." + th["name"], toks(sig)))
lib_toks = [t for _, t in lib]
NLIB = len(lib)
df = collections.Counter()
for t in lib_toks:
    for k in t:
        df[k] += 1
inv = collections.defaultdict(list)
for i, t in enumerate(lib_toks):
    for k in t:
        if df[k] <= 4000:
            inv[k].append(i)


def best_lib(q):
    cand = collections.Counter()
    for k, v in q.items():
        if k in inv:
            w = math.log(1 + NLIB / (1 + df[k]))
            for i in inv[k]:
                cand[i] += min(v, lib_toks[i][k]) * w
    best, bi = 0.0, None
    for i, _ in cand.most_common(150):
        s = sim(q, lib_toks[i])
        if s > best:
            best, bi = s, i
    return (lib[bi][0] if bi is not None else None), best


rows = []
for tid, d in D.items():
    if d.get("proved") or d.get("resolved") or d.get("claims_closed"):
        continue
    st = norm_ws(d.get("statement"))
    q = toks(st)
    is_cut = "-cut-" in tid
    load = (d.get("active_claims") or 0) + (d.get("pending_verifications") or 0)
    row = {
        "id": tid, "is_cut": is_cut, "points": d.get("points"), "age_h": (d.get("points", 1) - 1) / 20.0,
        "load": load, "depth": d.get("depth"), "track": d.get("track"), "role": d.get("role"),
        "challenge_only": bool(d.get("challenge_only")), "len": len(st), "statement": st,
        "zh": (d.get("plain_statement") or {}).get("zh", ""), "route_parent": d.get("route_parent"),
        "imports": d.get("imports"), "deps": d.get("depends_on"),
        "rh": bool(re.search(r"RiemannHypothesis|GRH|DirichletCharacter|LFunction", st)),
        "heavy": sorted({h for h in HEAVY if h in st}),
        "quants": len(re.findall(r"∀|∃", st)),
    }
    if is_cut:
        pos = (d.get("cut_origin") or {}).get("position")
        best, bs, posmatch, poss = None, 0.0, None, 0.0
        for h, i, b, txt, pt in prem_all:
            s = sim(q, pt)
            if s > bs:
                best, bs = (h, i, b, txt), s
            if i == pos and s > poss:
                posmatch, poss = (h, i, b, txt), s
        row["match"] = {"cut": best[0], "pos": best[1], "binder": best[2], "src": best[3], "score": round(bs, 3),
                        "declared_pos": pos, "pos_score": round(poss, 3), "agree": best[1] == pos}
        c = cut_info[best[0]]
        row["binder_used_in_cut_proof"] = c["used"].get(best[2])
        # sibling premises (readable source) and author comments
        ci = next(x for x in cuts if x["hex"] == best[0])
        row["cut"] = {"hex": best[0], "conclusion": ci["conclusion"],
                      "premises": [{"binder": p["binder"], "text": p["text"], "used": c["used"].get(p["binder"])} for p in ci["premises"]],
                      "child_zh": ci["child_zh"], "child_en": ci["child_en"]}
        row["variant_of_parent"] = sim(q, c["concl_toks"])
    pp = parent_proved(d.get("route_parent") if is_cut else None)
    row["parent_proved"] = pp
    if not is_cut:
        deps = d.get("depends_on") or []
        row["deps_proved"] = [parent_proved(x) for x in deps]
    name, score = best_lib(q)
    row["lib"] = {"name": name, "score": round(score, 3)}
    rows.append(row)

json.dump(rows, open(out_json, "w", encoding="utf-8"), ensure_ascii=False)

# ---- summary
live = [r for r in rows]
print("live (not proved / not closed): %d  | cut-children: %d  | registry: %d" % (len(live), sum(r["is_cut"] for r in live), sum(not r["is_cut"] for r in live)))
cc = [r for r in live if r["is_cut"]]
print("cut-children match quality: agree with declared position: %d / %d ; score>=0.6: %d ; <0.4: %d" % (
    sum(r["match"]["agree"] for r in cc), len(cc), sum(r["match"]["score"] >= 0.6 for r in cc), sum(r["match"]["score"] < 0.4 for r in cc)))
print("cut-children with parent already proved: %d ; of which premise is near-identical to parent conclusion (>=0.75): %d ; load0: %d" % (
    sum(1 for r in cc if r["parent_proved"]), sum(1 for r in cc if r["parent_proved"] and r["variant_of_parent"] >= 0.75),
    sum(1 for r in cc if r["parent_proved"] and r["load"] == 0)))
print("near-identical verified theorem in library (>=0.8): %d" % sum(1 for r in live if r["lib"]["score"] >= 0.8))
print("elementary-looking (no heavy tokens): %d ; elementary & len<=350: %d" % (sum(not r["heavy"] for r in live), sum((not r["heavy"]) and r["len"] <= 350 for r in live)))
print("registry tasks with all deps proved: %d / %d" % (sum(1 for r in live if not r["is_cut"] and r["deps_proved"] and all(r["deps_proved"])), sum(1 for r in live if not r["is_cut"])))
