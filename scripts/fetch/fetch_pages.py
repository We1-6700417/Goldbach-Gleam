"""Fetch numbered JSON pages from a public API with retries. Usage:
fetch_pages.py URL_TEMPLATE FIRST LAST OUTDIR WORKERS   (URL_TEMPLATE uses {page})"""
import sys, json, time, os, urllib.request
from concurrent.futures import ThreadPoolExecutor

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
base, first, last, outdir, workers = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5])
UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/130.0 Safari/537.36"


def fetch(page):
    url = base.format(page=page)
    err = None
    for attempt in range(5):
        t0 = time.time()
        try:
            req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "application/json"})
            with urllib.request.urlopen(req, timeout=180) as r:
                data = json.loads(r.read())
            with open(os.path.join(outdir, "p%d.json" % page), "w", encoding="utf-8") as f:
                json.dump(data, f, ensure_ascii=False)
            return "page %-3d ok   rows=%-4s total=%-5s %.1fs" % (page, len(data.get("gaps", data.get("results", []))), data.get("total"), time.time() - t0)
        except Exception as e:  # retry transient 5xx / timeouts
            err = repr(e)[:120]
            time.sleep(3 * (attempt + 1))
    return "page %-3d FAIL %s" % (page, err)


with ThreadPoolExecutor(workers) as ex:
    for line in ex.map(fetch, range(first, last + 1)):
        print(line, flush=True)
