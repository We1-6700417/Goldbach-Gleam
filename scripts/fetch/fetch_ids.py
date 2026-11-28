"""Fetch per-lemma details for every task id found in an avail-dir of tasks_*.json files.
Usage: fetch_ids.py AVAIL_DIR OUT_DIR WORKERS"""
import sys, json, time, os, glob, urllib.request, urllib.error
from concurrent.futures import ThreadPoolExecutor

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
avail_dir, out_dir, workers = sys.argv[1], sys.argv[2], int(sys.argv[3])
UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/130.0 Safari/537.36"
ids = []
for p in sorted(glob.glob(os.path.join(avail_dir, "tasks_*.json"))):
    ids += [t["id"] for t in json.load(open(p, encoding="utf-8"))["tasks"]]
ids = list(dict.fromkeys(ids))
os.makedirs(out_dir, exist_ok=True)


def fetch(i):
    url = "https://www.goldbach.tech/api/task?lemma=" + i
    err = None
    for attempt in range(6):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "application/json"})
            with urllib.request.urlopen(req, timeout=120) as r:
                raw = r.read()
            data = json.loads(raw)
            if not isinstance(data, dict) or "id" not in data:
                raise ValueError("unexpected body")
            with open(os.path.join(out_dir, i + ".json"), "wb") as f:
                f.write(raw)
            time.sleep(0.15)
            return True
        except Exception as e:  # noqa
            err = repr(e)[:100]
            time.sleep(2 + 3 * attempt)
    print("FAIL", i, err, flush=True)
    return False


ok = 0
t0 = time.time()
with ThreadPoolExecutor(workers) as ex:
    for r in ex.map(fetch, ids):
        ok += bool(r)
print("fetched %d / %d in %.1fs -> %s" % (ok, len(ids), time.time() - t0, out_dir))
