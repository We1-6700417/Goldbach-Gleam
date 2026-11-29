"""Group live tasks into families (same statement skeleton up to numeric constants) and show
the hierarchy given by route_parent / cut_origin.

Usage: live_families.py DETAILS_DIR OUT_TXT
"""
import sys, json, glob, os, re, collections
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
dd, out = sys.argv[1], sys.argv[2]
rows = [json.load(open(p, encoding="utf-8")) for p in sorted(glob.glob(os.path.join(dd, "*.json")))]
rows.sort(key=lambda t: t["id"])
rows = [t for t in rows if not (t["proved"] or t["claims_closed"] or t["resolved"])]
g = lambda t, k, d=None: t.get(k, d)
NUM = re.compile(r"(?<![\w.])(\d+(?:\.\d+)?)(?![\w.])")


def skel(s):
    """Replace numeric literals by # and normalise whitespace."""
    return " ".join(NUM.sub("#", s).split())


fam = collections.defaultdict(list)
for t in rows:
    fam[skel(t["statement"])].append(t)
live = lambda t: sum(1 for c in g(t, "cuts", []) if c.get("status") == "live")

lines = []
P = lines.append
P(f"tasks {len(rows)}, families {len(fam)}")
P("")
P("== families with >= 2 members: size, depth range, members (numbers in the statement)")
for k, ts in sorted(fam.items(), key=lambda kv: -len(kv[1])):
    if len(ts) < 2:
        continue
    P(f"-- family size {len(ts)}  depth {sorted(set(g(t,'depth') for t in ts))}  "
      f"track {g(ts[0],'track')}  skeleton {len(k)} chars")
    P(f"   {k[:300]}")
    for t in sorted(ts, key=lambda t: (g(t, "depth", 0), t["id"])):
        nums = NUM.findall(t["statement"])
        P(f"   {t['id']:46s} d={g(t,'depth')} pts={g(t,'points')} claims={g(t,'active_claims',0)} "
          f"live={live(t)} takes={g(t,'takes_cuts')} nums={nums[:14]}")
P("")
P("== hierarchy: route_parent -> open children (depth), live cuts on the parent")
hp = collections.defaultdict(list)
for t in rows:
    hp[g(t, "route_parent") or g(t, "cut_origin") or "<root>"].append(t)
for par, ts in sorted(hp.items(), key=lambda kv: -len(kv[1])):
    P(f"{par:50s} open children {len(ts):3d}  depths {sorted(collections.Counter(g(t,'depth') for t in ts).items())}"
      f"  takes_cuts={g(ts[0],'takes_cuts')} cut_reason={g(ts[0],'cut_reason')}")
P("")
P("== children named in live cuts of open tasks, with their availability")
child_of = collections.defaultdict(set)
for t in rows:
    for c in g(t, "cuts", []):
        if c.get("status") == "live":
            for ch in c.get("children", []):
                child_of[ch].add(t["id"])
avail = {t["id"] for t in rows}
n_all = sum(len(v) for v in child_of.values())
P(f"distinct children referenced by live cuts of open tasks: {len(child_of)}; available among them: "
  f"{len(set(child_of) & avail)}; not available (proved/closed/unknown): {len(set(child_of) - avail)}")
P("-- parents with a live cut where every child is available (the reduction already exists; what is left is the children)")
cnt = 0
for t in rows:
    for c in g(t, "cuts", []):
        if c.get("status") == "live" and c.get("children") and all(ch in avail for ch in c["children"]):
            cnt += 1
            if cnt <= 40:
                P(f"   {t['id']}  children {c['children']}")
P(f"   total {cnt}")
open(out, "w", encoding="utf-8").write("\n".join(lines))
print("\n".join(lines[:400]))
