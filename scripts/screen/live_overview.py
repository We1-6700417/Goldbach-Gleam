"""Overview of the live task details: status flags, depth, tracks, cut availability.
Usage: live_overview.py DETAILS_DIR"""
import sys, json, glob, os, collections
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
dd = sys.argv[1]
rows = [json.load(open(p, encoding="utf-8")) for p in sorted(glob.glob(os.path.join(dd, "*.json")))]
rows.sort(key=lambda t: t["id"])
n_all = len(rows)
rows = [t for t in rows if not (t["proved"] or t["claims_closed"] or t["resolved"])]
print(f"listed {n_all}, still open (not proved / claims_closed / resolved) {len(rows)}")
print("tasks:", len(rows))
keys = collections.Counter(k for t in rows for k in t)
print("field coverage:", dict(keys.most_common()))
C = collections.Counter
g = lambda t, k, d=None: t.get(k, d)
print("proved:", C(g(t, "proved") for t in rows), " claims_closed:", C(g(t, "claims_closed") for t in rows),
      " resolved:", C(g(t, "resolved") for t in rows), " refutation:", C(g(t, "refutation") is not None for t in rows))
print("challenge_only:", C(g(t, "challenge_only") for t in rows), " role:", C(g(t, "role") for t in rows))
print("takes_cuts:", C(g(t, "takes_cuts") for t in rows), " cut_reason:", C(g(t, "cut_reason") for t in rows))
print("depth:", sorted(C(g(t, "depth", -1) for t in rows).items()))
live = lambda t: sum(1 for c in g(t, "cuts", []) if c.get("status") == "live")
print("live cuts:", sorted(C(live(t) for t in rows).items()))
print("active_claims:", sorted(C(g(t, "active_claims", 0) for t in rows).items()),
      " pending_verifications:", sorted(C(g(t, "pending_verifications", 0) for t in rows).items()))
print("statement length buckets (200 chars):", sorted(C(min(len(t["statement"]) // 200 * 200, 2000) for t in rows).items()))
print()
print("track: n, unclaimed, cuttable (takes_cuts & live<3 & not challenge), points median, depth0, short(<600 chars), non-challenge")
by = collections.defaultdict(list)
for t in rows: by[g(t, "track", "?")].append(t)
def med(xs):
    xs = sorted(xs); return xs[len(xs)//2] if xs else 0
for tr, ts in sorted(by.items(), key=lambda kv: -len(kv[1])):
    cuttable = [t for t in ts if g(t, "takes_cuts") and live(t) < 3 and not g(t, "challenge_only")]
    print(f"{tr:36s} n={len(ts):3d} unclaimed={sum(1 for t in ts if g(t,'active_claims',0)==0):3d} "
          f"cuttable={len(cuttable):3d} pts~{med([(g(t,'points') or 0) for t in ts]):5d} "
          f"depth0={sum(1 for t in ts if g(t,'depth',-1)==0):3d} short={sum(1 for t in ts if len(t['statement'])<600):3d} "
          f"nonch={sum(1 for t in ts if not g(t,'challenge_only')):3d}")
