"""For each claimable task, find the most similar verified theorem (sequence comparison of token skeletons).
Usage: match2.py SCREEN_JSON INDEX_JSON OUT_JSON"""
import sys, json, re, math, collections, difflib

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
rows = json.load(open(sys.argv[1], encoding="utf-8"))
idx = json.load(open(sys.argv[2], encoding="utf-8"))

TOK = re.compile(r"[A-Za-z_][A-Za-z0-9_.'!?]*|[0-9]+(?:\\.[0-9]+)?|[^\sA-Za-z0-9_]")
SINGLE = re.compile(r"^[a-zA-Z](?:\d+)?$")
NOISE = set("( ) { } , : ↑".split())
SRC_ALIAS = [(r"(?<![\w.])range\b", "Finset.range"), (r"(?<![\w.])Icc\b", "Finset.Icc"), (r"(?<![\w.])Ico\b", "Finset.Ico"),
             (r"(?<![\w.])Ioc\b", "Finset.Ioc"), (r"(?<![\w.])Ioo\b", "Finset.Ioo"), (r"(?<![\w.])filter\b", "Finset.filter"),
             (r"(?<![\w.])univ\b", "Finset.univ"), (r"(?<![\w.])biUnion\b", "Finset.biUnion"), (r"(?<![\w.])card\b", "Finset.card"),
             (r"(?<![\w.])prod\b", "Finset.prod"), (r"(?<![\w.])disjoint\b", "Finset.disjoint"), (r"(?<![\w.])prod\b", "Finset.prod")]
NORM_CAST = re.compile(r"\((\d+(?:\.\d+)?(?:e-\d+)?) : [ℕℝℤℂℚ]\)")


def toks(s, source=False):
    s = NORM_CAST.sub(r"\1", s)
    if source:
        for pat, rep in SRC_ALIAS:
            s = re.sub(pat, rep, s)
        s = re.sub(r"\(\s*([0-9]+(?:/[0-9]+)?)\s*:\s*[ℝℤℚ]\s*\)", r"\1", s)
        s = re.sub(r"\bby classical\b|\bexact\b|\blet\b|\bhave\b", " ", s)
    return [t for t in TOK.findall(s) if t not in NOISE and not SINGLE.match(t)]


lib = []  # (label, tokens, text)
for t in idx["tasks"]:
    if t.get("statement"):
        lib.append(("Cuts.Task" + t["hex"], toks(t["statement"]), t["statement"]))
for g in idx["goldbach"]:
    mod = g["module"].replace("Conjectures.Goldbach.", "G.")
    for th in g["theorems"]:
        if th["name"].startswith("private"):
            continue
        sig = th["signature"]
        sig = re.sub(r"^(?:@\[[^\]]*\]\s+)?(?:private |protected |noncomputable |nonrec )*theorem\s+\S+\s*:?", "", sig)
        lib.append((mod + "." + th["name"], toks(sig, True), sig))
N = len(lib)
bags = [collections.Counter(t) for _, t, _ in lib]
df = collections.Counter()
for b in bags:
    for k in b:
        df[k] += 1
idf = {k: math.log(1 + N / (1 + v)) for k, v in df.items()}
inv = collections.defaultdict(list)
for i, b in enumerate(bags):
    for k in b:
        if df[k] <= 3000:
            inv[k].append(i)


def best(qt):
    q = collections.Counter(qt)
    qw = sum(c * idf.get(k, 1.0) for k, c in q.items())
    cand = collections.Counter()
    for k, c in q.items():
        for i in inv.get(k, ()):
            cand[i] += min(c, bags[i][k]) * idf.get(k, 1.0)
    out = []
    for i, w in cand.most_common(60):
        cover = w / qw if qw else 0.0
        if cover < 0.45:
            break
        r = difflib.SequenceMatcher(None, qt, lib[i][1], autojunk=False).ratio()
        out.append((r, cover, i))
    out.sort(reverse=True)
    return out[:2]


res = []
for row in rows:
    qt = toks(row["statement"])
    b = best(qt)
    res.append({"id": row["id"], "load": row["load"], "len": row["len"], "track": row["track"], "is_cut": row["is_cut"],
                "statement": row["statement"], "zh": row["zh"],
                "best": [{"name": lib[i][0], "ratio": round(r, 3), "cover": round(c, 3), "sig": re.sub(r"\s+", " ", lib[i][2])[:900]} for r, c, i in b]})
json.dump(res, open(sys.argv[3], "w", encoding="utf-8"), ensure_ascii=False)
res.sort(key=lambda x: -(x["best"][0]["ratio"] if x["best"] else 0))
hist = collections.Counter((int(x["best"][0]["ratio"] * 20) if x["best"] else -1) for x in res)
print("library theorems:", N, "| tasks:", len(res))
print("best-ratio histogram (bucket = ratio*20):", dict(sorted(hist.items())))
print("\n>= 0.80: %d | 0.70-0.80: %d | 0.60-0.70: %d" % (
    sum(1 for x in res if x["best"] and x["best"][0]["ratio"] >= 0.8),
    sum(1 for x in res if x["best"] and 0.7 <= x["best"][0]["ratio"] < 0.8),
    sum(1 for x in res if x["best"] and 0.6 <= x["best"][0]["ratio"] < 0.7)))
