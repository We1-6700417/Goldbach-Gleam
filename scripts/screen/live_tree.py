"""Print one route's open children with plain statements.
Usage: live_tree.py DETAILS_DIR ROUTE_PARENT [--full]"""
import sys, json, glob, os
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
dd, parent = sys.argv[1], sys.argv[2]
full = "--full" in sys.argv
rows = [json.load(open(p, encoding="utf-8")) for p in sorted(glob.glob(os.path.join(dd, "*.json")))]
rows = [t for t in rows if not (t["proved"] or t["claims_closed"] or t["resolved"])]
by = {t["id"]: t for t in rows}
live = lambda t: [c for c in t.get("cuts", []) if c.get("status") == "live"]
p = by.get(parent)
if p:
    zh = p.get("plain_statement", {}).get("zh", "")
    print(f"PARENT {parent}  depth={p.get('depth')} pts={p.get('points')} takes_cuts={p.get('takes_cuts')} reason={p.get('cut_reason')} live_cuts={len(live(p))}")
    print("  zh:", zh[:400])
    print("  brief:", (p.get("brief") or {}).get("zh", "")[:500])
    if full:
        print("  stmt:", p["statement"][:1500])
    for c in live(p):
        print("   cut children:", c.get("children"), "| handle", c.get("handle"))
kids = [t for t in rows if t.get("route_parent") == parent]
kids.sort(key=lambda t: (t.get("depth", 0), t["id"]))
print(f"open children: {len(kids)}")
for t in kids:
    zh = t.get("plain_statement", {}).get("zh", "")
    print(f"d={t.get('depth')} pts={t.get('points')} claims={t.get('active_claims',0)} live={len(live(t))} takes={t.get('takes_cuts')} {t['id'].replace('L-goldbach-cut-','cut-')}")
    print("    ", zh[:330])
    if full:
        print("     STMT:", t["statement"][:900])
