"""Show full records of the given task IDs (short ids allowed: cut-xxxxxxxx or the 24-hex tail).
Usage: live_show.py DETAILS_DIR ID..."""
import sys, json, glob, os
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
dd = sys.argv[1]
idx = {}
for p in glob.glob(os.path.join(dd, "*.json")):
    i = os.path.basename(p)[:-5]
    idx[i] = p; idx[i.replace("L-goldbach-cut-", "cut-")] = p; idx[i[-24:]] = p
for want in sys.argv[2:]:
    p = idx.get(want)
    if not p and want.startswith("cut-"):          # allow an 8-hex prefix
        cands = [q for i, q in idx.items() if i.startswith("cut-" + want[4:]) and len(i) == 28]
        p = cands[0] if len(cands) == 1 else None
    if not p:
        print("no such task:", want); continue
    t = json.load(open(p, encoding="utf-8"))
    print("=" * 110)
    print(t["id"], "| proved", t["proved"], "closed", t["claims_closed"], "resolved", t["resolved"], "| depth", t.get("depth"),
          "| pts", t.get("points"), "| claims", t.get("active_claims"), "pending", t.get("pending_verifications"),
          "| takes_cuts", t.get("takes_cuts"), t.get("cut_reason"), "| parent", t.get("route_parent"))
    zh = (t.get("plain_statement") or {}).get("zh", ""); en = (t.get("plain_statement") or {}).get("en", "")
    print("zh:", zh); print("en:", en)
    if t.get("brief"): print("brief:", t["brief"].get("zh", ""))
    if t.get("source"): print("source:", t["source"], "| imports:", t.get("imports"))
    print("STMT:", t["statement"])
    for c in t.get("cuts", []):
        print("  cut:", c.get("status"), "handle", c.get("handle"), "pr", c.get("pr"), "children", c.get("children"), "reason", c.get("reason"))
