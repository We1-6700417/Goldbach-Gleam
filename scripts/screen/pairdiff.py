"""Token-level diff between each claimable statement and its best verified match.
Usage: pairdiff.py MATCH2_JSON INDEX_JSON OUT"""
import sys, json, re, difflib

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
res = json.load(open(sys.argv[1], encoding="utf-8"))
idx = json.load(open(sys.argv[2], encoding="utf-8"))
task_stmt = {("Cuts.Task" + t["hex"]): t["statement"] for t in idx["tasks"]}
# full signatures for Goldbach modules
libsig = {}
for g in idx["goldbach"]:
    mod = g["module"].replace("Conjectures.Goldbach.", "G.")
    for th in g["theorems"]:
        libsig[mod + "." + th["name"]] = th["signature"]

CHAR = re.compile(r"\s+")
out = []
n = 0
for x in sorted(res, key=lambda x: -(x["best"][0]["ratio"] if x["best"] else 0)):
    if not x["best"] or x["best"][0]["ratio"] < 0.8:
        continue
    b = x["best"][0]
    full = task_stmt.get(b["name"]) or libsig.get(b["name"]) or b["sig"]
    a = CHAR.sub(" ", x["statement"]).strip()
    c = CHAR.sub(" ", full).strip()
    ta = a.replace("(", " ( ").replace(")", " ) ").replace(",", " , ").split()
    tc = c.replace("(", " ( ").replace(")", " ) ").replace(",", " , ").split()
    sm = difflib.SequenceMatcher(None, ta, tc, autojunk=False)
    ops = [o for o in sm.get_opcodes() if o[0] != "equal"]
    n += 1
    out.append("● %s | 在途=%d | %s | 相似度=%.3f | 差异片段=%d" % (x["id"], x["load"], x["track"], b["ratio"], len(ops)))
    out.append("    对比: %s" % b["name"])
    if len(ta) != len(tc) or ops:
        for tag, i1, i2, j1, j2 in ops[:12]:
            ctx_a = " ".join(ta[max(0, i1 - 5):i1]) + "  【" + " ".join(ta[i1:i2]) + "】  " + " ".join(ta[i2:i2 + 5])
            ctx_c = " ".join(tc[max(0, j1 - 5):j1]) + "  【" + " ".join(tc[j1:j2]) + "】  " + " ".join(tc[j2:j2 + 5])
            out.append("    待证: ...%s" % ctx_a)
            out.append("    已证: ...%s" % ctx_c)
        if len(ops) > 12:
            out.append("    ... 还有 %d 处差异" % (len(ops) - 12))
    else:
        out.append("    token 序列完全相同")
json.dump({"n": n}, open(sys.argv[3], "w"))
open(sys.argv[3] + ".txt", "w", encoding="utf-8").write("\n".join(out) + "\n")
print("pairs:", n, "| output lines:", len(out))
