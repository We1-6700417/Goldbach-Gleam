import sys, json, datetime
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
d = json.load(open(sys.argv[1], encoding="utf-8"))
def short(x, n=260):
    s = x if isinstance(x, str) else json.dumps(x, ensure_ascii=False)
    s = s.replace("\n", " ")
    return s if len(s) <= n else s[:n] + " …"
acts = d["desk"]["activities"]
print("### activities sample keys:", list(acts[0].keys()) if acts else None)
for a in acts[:14]:
    print("  ", short(a, 420))
print("\n### tracks sample")
for t in d["tracks"][:4]:
    print("  keys:", list(t.keys()), short(t, 700))
r = json.load(open(sys.argv[2], encoding="utf-8"))
print("\n### records keys:", list(r.keys()) if isinstance(r, dict) else type(r))
print(short(r, 1500))
for ts in (d["desk"]["rankings"].get("latest_accepted_at"),):
    if ts: print("\nlatest accepted:", datetime.datetime.fromtimestamp(ts, datetime.timezone(datetime.timedelta(hours=8))).isoformat(), "(UTC+8)")
