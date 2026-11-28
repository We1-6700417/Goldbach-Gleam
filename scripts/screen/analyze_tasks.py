"""Summarise the claimable task list joined with the frozen registry.
Usage: analyze_tasks.py AVAIL_DIR GAPS_JSON [show_n]"""
import sys, json, collections, glob, os

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
avail_dir, gaps_path = sys.argv[1], sys.argv[2]
show_n = int(sys.argv[3]) if len(sys.argv) > 3 else 25

avail = []
for p in sorted(glob.glob(os.path.join(avail_dir, "tasks_*.json"))):
    avail += json.load(open(p, encoding="utf-8"))["tasks"]
gaps = {g["id"]: g for g in json.load(open(gaps_path, encoding="utf-8"))["gaps"]}


def age_h(points):  # 1 point at publish, +1 per 3 minutes unsolved
    return (points - 1) * 3 / 60


def stat_len(t):
    g = gaps.get(t["id"])
    return len(g["statement"]) if g else None


def load(t):
    return (t.get("active_claims") or 0) + (t.get("pending_verifications") or 0)


print("available tasks: %d (unique %d)" % (len(avail), len({t["id"] for t in avail})))
inreg = [t for t in avail if t["id"] in gaps]
cuts = [t for t in avail if "-cut-" in t["id"]]
print("  in gaps.json: %d | generated cut-lemmas: %d | other: %d" % (len(inreg), len(cuts), len(avail) - len(inreg) - len(cuts)))
print("  role:", dict(collections.Counter(t.get("role") for t in avail)))
print("  challenge_only:", dict(collections.Counter(t.get("challenge_only") for t in avail)))
print("  load (active_claims+pending):", dict(sorted(collections.Counter(min(load(t), 6) for t in avail).items())))

print("\n== by age bucket (points -> hours since publish) ==")
buckets = [(0, 2.5), (2.5, 10), (10, 30), (30, 60), (60, 96), (96, 1e9)]
for lo, hi in buckets:
    grp = [t for t in avail if lo <= age_h(t["points"]) < hi]
    if not grp:
        continue
    free = [t for t in grp if load(t) == 0]
    auto = [t for t in free if not t.get("challenge_only")]
    lens = sorted(x for x in (stat_len(t) for t in grp) if x is not None)
    med = lens[len(lens) // 2] if lens else 0
    label = "<%gh" % hi if hi < 1e9 else ">=96h"
    print("  %-7s n=%-4d load0=%-4d load0+auto-assignable=%-4d challenge_only=%-3d  stmt median=%d chars" % (
        label, len(grp), len(free), len(auto), sum(1 for t in grp if t.get("challenge_only")), med))

print("\n== by track: n / load0 / median age ==")
tracks = collections.defaultdict(list)
for t in avail:
    tracks[t.get("track")].append(t)
for k, v in sorted(tracks.items(), key=lambda kv: -len(kv[1])):
    ages = sorted(age_h(t["points"]) for t in v)
    print("  %-42s n=%-4d load0=%-3d challenge_only=%-3d median_age=%5.1fh" % (
        k, len(v), sum(1 for t in v if load(t) == 0), sum(1 for t in v if t.get("challenge_only")), ages[len(ages) // 2]))


def row(t, n=100):
    zh = (t.get("plain_statement") or {}).get("zh", "")
    print("  %-58s %5.1fh load=%d %s len=%-5s %s" % (
        t["id"], age_h(t["points"]), load(t), "C" if t.get("challenge_only") else " ", stat_len(t), zh[:n]))


print("\n== %d freshest tasks (lowest points) ==" % show_n)
for t in sorted(avail, key=lambda t: t["points"])[:show_n]:
    row(t)

free_auto = [t for t in avail if load(t) == 0 and not t.get("challenge_only")]
print("\n== uncontested + auto-assignable (load=0, not challenge_only): %d tasks; freshest %d ==" % (len(free_auto), show_n))
for t in sorted(free_auto, key=lambda t: t["points"])[:show_n]:
    row(t)

busy = [t for t in avail if load(t) >= 1]
print("\n== contested tasks (load>=1): %d; by load ==" % len(busy), dict(sorted(collections.Counter(load(t) for t in busy).items())))
for t in sorted(busy, key=lambda t: -load(t))[:12]:
    row(t)
