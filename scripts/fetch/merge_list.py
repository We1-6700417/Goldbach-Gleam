"""Merge api/tasks pages into one JSON list and print a summary.
Usage: merge_list.py PAGE_DIR OUT_JSON"""
import sys, json, os, glob, collections
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
page_dir, out = sys.argv[1], sys.argv[2]
tasks, seen = [], set()
for p in sorted(glob.glob(os.path.join(page_dir, "tasks_*.json")), key=lambda s: int(s.rsplit("_", 1)[1].split(".")[0])):
    for t in json.load(open(p, encoding="utf-8")).get("tasks", []):
        if t["id"] not in seen:
            seen.add(t["id"]); tasks.append(t)
json.dump(tasks, open(out, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
print("merged", len(tasks))
print("keys:", sorted(tasks[0].keys()))
print("sample:", json.dumps(tasks[0], ensure_ascii=False)[:900])
for k in ("track", "challenge_only", "depth", "status", "kind", "level"):
    if k in tasks[0]:
        print(k, collections.Counter(str(t.get(k)) for t in tasks).most_common(12))
print("active_claims:", collections.Counter(len(t.get("active_claims") or []) if isinstance(t.get("active_claims"), list) else t.get("active_claims") for t in tasks).most_common(8))
pre = collections.Counter(t["id"].rsplit("-", 1)[0][:22] for t in tasks)
print("id prefixes:", pre.most_common(12))
