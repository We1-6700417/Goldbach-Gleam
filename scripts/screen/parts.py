import sys, json
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
d = json.load(open(sys.argv[1], encoding="utf-8"))
def short(x, n=300):
    s = x if isinstance(x, str) else json.dumps(x, ensure_ascii=False)
    s = s.replace("\n", " ")
    return s if len(s) <= n else s[:n] + " …(%d chars)" % len(s)
print("### counts:", json.dumps(d["counts"], ensure_ascii=False))
print("\n### results")
for r in d["results"]:
    for k, v in r.items():
        print("  %s: %s" % (k, short(v, 600)))
print("\n### program_counts (first 6 + totals)")
tot = {}
for name, pc in d["program_counts"].items():
    print("  %-48s %s" % (name, json.dumps(pc, ensure_ascii=False)))
print("\n### route_counts.__core / __goal")
for k in ("__core", "__goal"):
    print("  %s: %s" % (k, json.dumps(d["route_counts"].get(k), ensure_ascii=False)[:900]))
print("\n### desk keys:", list(d["desk"].keys()))
print("active:", d["desk"]["active"], " sessions:", d["desk"]["sessions"])
ag = d["desk"]["agent_rankings"]
print("\n### agent_rankings keys:", list(ag.keys()))
for k, v in ag.items():
    if isinstance(v, list):
        print("  [%s] %d entries" % (k, len(v)))
        for e in v[:10]:
            print("     ", short(e, 330))
    else:
        print("  [%s] %s" % (k, short(v, 330)))
rk = d["desk"]["rankings"]
print("\n### rankings keys:", list(rk.keys()))
for k, v in rk.items():
    if isinstance(v, list):
        print("  [%s] %d entries" % (k, len(v)))
        for e in v[:10]:
            print("     ", short(e, 330))
    else:
        print("  [%s] %s" % (k, short(v, 330)))
