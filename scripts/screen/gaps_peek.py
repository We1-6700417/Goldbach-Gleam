import sys, json, collections
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
d = json.load(open(sys.argv[1], encoding="utf-8"))
gaps = d["gaps"]
print("gaps:", len(gaps))
print("keys of gap[0]:", list(gaps[0].keys()))
for k in gaps[0]:
    v = gaps[0][k]
    s = v if isinstance(v, str) else json.dumps(v, ensure_ascii=False)
    s = s.replace("\n", " ")
    print("  %-14s %s" % (k, s if len(s) <= 500 else s[:500] + " …(%d chars)" % len(s)))
print()
keysets = collections.Counter(tuple(sorted(g.keys())) for g in gaps)
print("key sets:", dict(keysets))
for field in ("kind", "role", "program", "route", "track", "takes_cuts", "parallel", "assignment", "status"):
    vals = collections.Counter(json.dumps(g.get(field), ensure_ascii=False) for g in gaps)
    if len(vals) > 1 or "kind" in gaps[0]:
        print("%-12s %s" % (field, dict(vals.most_common(12))))
L = sorted(len(g.get("statement", "")) for g in gaps)
print("statement length chars: min=%d p25=%d median=%d p75=%d p90=%d max=%d" % (L[0], L[len(L)//4], L[len(L)//2], L[3*len(L)//4], L[9*len(L)//10], L[-1]))
