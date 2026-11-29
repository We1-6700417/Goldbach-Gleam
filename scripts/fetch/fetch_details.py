"""Fetch per-task details (api/task?lemma=ID) for every task in a merged list.
Usage: fetch_details.py TASKS_JSON OUT_DIR [WORKERS]
Direct connection (the desk is domestic); retry on 429/5xx; skip files already present."""
import sys, json, os, time, random, threading, queue
import urllib.request
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
tasks_json, out_dir = sys.argv[1], sys.argv[2]
workers = int(sys.argv[3]) if len(sys.argv) > 3 else 3
os.makedirs(out_dir, exist_ok=True)
ids = [t["id"] for t in json.load(open(tasks_json, encoding="utf-8"))]
todo = [i for i in ids if not os.path.exists(os.path.join(out_dir, i + ".json"))]
q = queue.Queue()
for i in todo: q.put(i)
lock = threading.Lock()
stats = {"ok": 0, "fail": 0, "429": 0}
UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/130.0 Safari/537.36"
opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
def work():
    while True:
        try: i = q.get_nowait()
        except queue.Empty: return
        url = "https://www.goldbach.tech/api/task?lemma=" + i
        for attempt in range(6):
            try:
                req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "application/json"})
                with opener.open(req, timeout=120) as r:
                    data = r.read()
                json.loads(data.decode("utf-8"))
                with open(os.path.join(out_dir, i + ".json"), "wb") as f: f.write(data)
                with lock: stats["ok"] += 1
                time.sleep(0.5)
                break
            except urllib.error.HTTPError as e:
                if e.code in (429, 502, 503, 504):
                    with lock: stats[str(e.code) if e.code == 429 else "fail"] += 1
                    time.sleep(4 + 6 * attempt + random.random() * 3)
                    continue
                with lock: stats["fail"] += 1
                print("FAIL", i, e.code, flush=True); break
            except Exception as e:
                time.sleep(10 * (attempt + 1))
        else:
            with lock: stats["fail"] += 1
            print("FAIL", i, "retries exhausted", flush=True)
ths = [threading.Thread(target=work) for _ in range(workers)]
[t.start() for t in ths]
t0 = time.time()
while any(t.is_alive() for t in ths):
    time.sleep(20)
    print(f"{int(time.time()-t0):4d}s ok={stats['ok']} fail={stats['fail']} 429={stats['429']} left={q.qsize()}", flush=True)
[t.join() for t in ths]
print("done", stats, flush=True)
