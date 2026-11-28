"""Fetch papers from arXiv by id (or find ids by title/author), through the local proxy.

Usage (always run with the project venv Python, from the project root):

  python -I scripts/fetch/fetch_papers.py get 1511.02032 1407.1914 [--html] [--only meta|bib|pdf|html]
  python -I scripts/fetch/fetch_papers.py search 'au:Johnston AND au:Starichkova' [--max 20]
  python -I scripts/fetch/fetch_papers.py meta 1511.02032            # print title/authors/journal-ref only
  python -I scripts/fetch/fetch_papers.py url NAME URL [--kind pdf|html|txt]   # one non-arXiv source

Layout (the per-paper directory holds downloaded files only):
  papers/pdf/<arxiv-id>/meta.xml       arXiv API Atom entry (title, authors, abstract, journal ref, doi)
  papers/pdf/<arxiv-id>/<arxiv-id>.bib BibTeX from arxiv.org/bibtex/<id>
  papers/pdf/<arxiv-id>/<arxiv-id>.pdf PDF (latest version)
  papers/pdf/<arxiv-id>/<arxiv-id>.html ar5iv HTML version (only with --html)
  papers/fetch_log.jsonl                append-only log of every attempt (script output, not a download)

Conventions:
  * every request goes through --proxy (default http://127.0.0.1:10808) unless --no-proxy;
  * requests are sequential and spaced by at least --delay seconds (default 3.0);
  * a failed request is retried --retries times (default 2) with back-off, then given up and logged;
  * an already-downloaded, non-empty, well-formed file is kept and not re-downloaded.
"""
import argparse
import json
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PDF_ROOT = ROOT / "papers" / "pdf"
LOG = ROOT / "papers" / "fetch_log.jsonl"
API = "https://export.arxiv.org/api/query"
UA = "goldbach-tech-lit-survey/0.1 (literature survey for a Lean formalization project; https://www.goldbach.tech)"
TIMEOUT = 120

_last_request = [0.0]
_opener = [None]


def log_event(rec):
    LOG.parent.mkdir(parents=True, exist_ok=True)
    with open(LOG, "a", encoding="utf-8") as f:
        f.write(json.dumps(rec, ensure_ascii=False) + "\n")


def build_opener(proxy):
    handlers = []
    if proxy:
        handlers.append(urllib.request.ProxyHandler({"http": proxy, "https": proxy}))
    else:
        handlers.append(urllib.request.ProxyHandler({}))
    _opener[0] = urllib.request.build_opener(*handlers)


def http_get(url, retries, delay):
    """Sequential rate-limited GET. Returns (status, bytes|None, error|None)."""
    err = None
    for attempt in range(retries + 1):
        wait = delay - (time.time() - _last_request[0])
        if wait > 0:
            time.sleep(wait)
        _last_request[0] = time.time()
        req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "*/*"})
        try:
            with _opener[0].open(req, timeout=TIMEOUT) as r:
                body = r.read()
                log_event({"ts": time.strftime("%Y-%m-%d %H:%M:%S"), "url": url,
                           "status": r.status, "bytes": len(body), "error": None})
                return "ok", body, None
        except urllib.error.HTTPError as e:
            err = "HTTP %s %s" % (e.code, e.reason)
            body = b""
            try:
                body = e.read(400)
            except Exception:  # noqa
                pass
            if e.code in (400, 401, 403, 404, 410, 429):  # not transient (403 captcha, 429 throttled): do not hammer
                log_event({"ts": time.strftime("%Y-%m-%d %H:%M:%S"), "url": url,
                           "status": e.code, "bytes": 0, "error": err})
                return "fail", None, err
        except Exception as e:  # noqa
            err = repr(e)[:200]
        log_event({"ts": time.strftime("%Y-%m-%d %H:%M:%S"), "url": url,
                   "status": None, "bytes": 0, "error": err, "attempt": attempt + 1})
        if attempt < retries:
            time.sleep(5 * (attempt + 1))
    return "fail", None, err


def well_formed(kind, body):
    if not body:
        return False
    if kind == "pdf":
        return body[:5] == b"%PDF-" and b"%%EOF" in body[-2048:]
    if kind == "meta":
        return b"<entry" in body or b"<feed" in body
    if kind == "bib":
        return b"@" in body[:200]
    if kind == "html":
        return b"<html" in body[:2000].lower() or b"<!doctype html" in body[:2000].lower()
    return len(body) > 0


def save(path, body):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".part")
    tmp.write_bytes(body)
    tmp.replace(path)


def existing(path, kind):
    if path.exists() and path.stat().st_size > 0:
        try:
            return well_formed(kind, path.read_bytes())
        except Exception:  # noqa
            return False
    return False


def parse_feed(xml_bytes):
    ns = {"a": "http://www.w3.org/2005/Atom", "arxiv": "http://arxiv.org/schemas/atom"}
    out = []
    root = ET.fromstring(xml_bytes.decode("utf-8", errors="replace"))
    for e in root.findall("a:entry", ns):
        g = lambda p: (e.find(p, ns).text.strip() if e.find(p, ns) is not None and e.find(p, ns).text else "")
        out.append({
            "id": re.sub(r"v\d+$", "", g("a:id").rsplit("/", 1)[-1]),
            "url": g("a:id"),
            "title": re.sub(r"\s+", " ", g("a:title")),
            "authors": [a.find("a:name", ns).text for a in e.findall("a:author", ns)],
            "published": g("a:published"),
            "updated": g("a:updated"),
            "journal_ref": g("arxiv:journal_ref"),
            "doi": g("arxiv:doi"),
            "comment": re.sub(r"\s+", " ", g("arxiv:comment")),
            "primary": (e.find("arxiv:primary_category", ns).get("term")
                        if e.find("arxiv:primary_category", ns) is not None else ""),
            "abstract": re.sub(r"\s+", " ", g("a:summary")),
        })
    return out


def show(e):
    print("id        : %s" % e["id"])
    print("title     : %s" % e["title"])
    print("authors   : %s" % "; ".join(e["authors"]))
    print("published : %s   updated: %s" % (e["published"][:10], e["updated"][:10]))
    print("journal   : %s" % (e["journal_ref"] or "-"))
    print("doi       : %s" % (e["doi"] or "-"))
    print("comment   : %s" % (e["comment"] or "-"))
    print("abstract  : %s" % e["abstract"])
    print()


def fetch_meta(ids, retries, delay):
    q = API + "?" + urllib.parse.urlencode({"id_list": ",".join(ids), "max_results": len(ids)})
    st, body, err = http_get(q, retries, delay)
    if st != "ok":
        print("META FAIL", ids, err)
        return []
    try:
        return parse_feed(body)
    except Exception as e:  # noqa
        print("META PARSE FAIL", ids, repr(e)[:160])
        return []


def cmd_meta(args):
    for i in range(0, len(args.ids), 20):
        for e in fetch_meta(args.ids[i:i + 20], args.retries, args.delay):
            show(e)


def cmd_search(args):
    q = API + "?" + urllib.parse.urlencode({"search_query": args.query, "max_results": args.max,
                                            "sortBy": "relevance"})
    st, body, err = http_get(q, args.retries, args.delay)
    if st != "ok":
        print("SEARCH FAIL", args.query, err)
        return
    try:
        res = parse_feed(body)
    except Exception as e:  # noqa
        print("SEARCH PARSE FAIL", repr(e)[:160])
        return
    print("query: %s  -> %d result(s)" % (args.query, len(res)))
    for e in res:
        print("%-14s %-11s %s" % (e["id"], e["updated"][:4], e["title"]))
        print("%-14s %-11s %s  [%s]" % ("", "", ", ".join(e["authors"]), e["journal_ref"] or e["comment"][:60]))
    print()


def cmd_get(args):
    kinds = ([k.strip() for k in args.only.split(",")] if args.only
             else ["meta", "bib", "pdf"] + [k.strip() for k in args.extra.split(",") if k.strip()])
    summary = []
    for pid in args.ids:
        pid = pid.strip()
        if not re.fullmatch(r"\d{4}\.\d{4,5}(v\d+)?|[a-z\-]+/\d{7}(v\d+)?", pid):
            print("SKIP malformed id:", pid)
            continue
        d = PDF_ROOT / pid
        res = {}
        if "meta" in kinds:
            path = d / "meta.xml"
            if existing(path, "meta"):
                res["meta"] = "cached"
            else:
                st, body, err = http_get(API + "?" + urllib.parse.urlencode({"id_list": pid, "max_results": 1}),
                                         args.retries, args.delay)
                if st == "ok" and well_formed("meta", body):
                    save(path, body)
                    res["meta"] = "ok"
                else:
                    res["meta"] = "FAIL " + str(err)
        if "bib" in kinds:
            path = d / (pid + ".bib")
            if existing(path, "bib"):
                res["bib"] = "cached"
            else:
                st, body, err = http_get("https://arxiv.org/bibtex/" + pid, args.retries, args.delay)
                if st == "ok" and well_formed("bib", body):
                    save(path, body)
                    res["bib"] = "ok"
                else:
                    res["bib"] = "FAIL " + str(err)
        if "pdf" in kinds:
            path = d / (pid + ".pdf")
            if existing(path, "pdf"):
                res["pdf"] = "cached"
            else:
                st, body, err = http_get("https://arxiv.org/pdf/" + pid, args.retries, args.delay)
                if st == "ok" and well_formed("pdf", body):
                    save(path, body)
                    res["pdf"] = "ok %d" % len(body)
                else:
                    res["pdf"] = "FAIL " + str(err)
        if "html" in kinds:
            path = d / (pid + ".html")
            if existing(path, "html"):
                res["html"] = "cached"
            else:
                st, body, err = http_get("https://ar5iv.labs.arxiv.org/html/" + pid, args.retries, args.delay)
                if st == "ok" and well_formed("html", body) and b"conversion" not in body[:3000].lower():
                    save(path, body)
                    res["html"] = "ok %d" % len(body)
                else:
                    res["html"] = "FAIL " + str(err)
                    if st == "ok":
                        res["html"] = "FAIL (ar5iv returned no conversion)"
        summary.append((pid, res))
        print("%-16s %s" % (pid, "  ".join("%s=%s" % kv for kv in res.items())), flush=True)
    bad = [p for p, r in summary if any(str(v).startswith("FAIL") for v in r.values())]
    print("\n%d paper(s), %d with a failed item%s" % (len(summary), len(bad), (": " + ", ".join(bad)) if bad else ""))
    print("log: %s" % LOG)


def cmd_url(args):
    """Download a non-arXiv source (journal PDF, preprint on a homepage) into papers/pdf/<name>/."""
    kind = args.kind
    ext = {"pdf": ".pdf", "html": ".html", "txt": ".txt"}.get(kind, ".bin")
    path = PDF_ROOT / args.name / (args.filename or (args.name + ext))
    if existing(path, kind):
        print("%-28s cached  %s" % (args.name, path))
        return
    st, body, err = http_get(args.url, args.retries, args.delay)
    if st == "ok" and well_formed(kind, body):
        save(path, body)
        print("%-28s ok %8d bytes -> %s" % (args.name, len(body), path))
    else:
        print("%-28s FAIL %s%s" % (args.name, err or "", "" if st == "ok" else " (body not %s)" % kind))
        if st == "ok":
            # keep a short diagnostic of what came back instead of the expected file type
            head = body[:300].decode("utf-8", errors="replace").replace("\n", " ")
            print("%-28s      head: %s" % ("", head))


def main():
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--proxy", default="http://127.0.0.1:10808", help="HTTP(S) proxy for arXiv (default %(default)s)")
    ap.add_argument("--no-proxy", action="store_true", help="connect directly")
    ap.add_argument("--delay", type=float, default=3.0, help="minimum seconds between requests (default %(default)s)")
    ap.add_argument("--retries", type=int, default=2, help="retries after a failed request (default %(default)s)")
    sub = ap.add_subparsers(dest="cmd", required=True)
    g = sub.add_parser("get", help="download meta/bib/pdf (and --html) for arXiv ids")
    g.add_argument("ids", nargs="+")
    g.add_argument("--only", default="", help="comma list of meta,bib,pdf,html")
    g.add_argument("--html", action="store_true", help="also fetch the ar5iv HTML version")
    g.add_argument("--extra", default="", help="extra kinds to fetch: html")
    m = sub.add_parser("meta", help="print arXiv metadata for ids")
    m.add_argument("ids", nargs="+")
    s = sub.add_parser("search", help="search arXiv (e.g. 'ti:\"sign change\" AND au:Trudgian')")
    s.add_argument("query")
    s.add_argument("--max", type=int, default=10)
    u = sub.add_parser("url", help="download one non-arXiv URL into papers/pdf/<name>/ (journal, author page)")
    u.add_argument("name", help="directory name under papers/pdf/ (e.g. rosser-schoenfeld-1962)")
    u.add_argument("url")
    u.add_argument("--kind", default="pdf", choices=["pdf", "html", "txt"], help="how to validate the body")
    u.add_argument("--filename", default="", help="file name inside the directory (default <name>.<ext>)")
    args = ap.parse_args()
    build_opener(None if args.no_proxy else args.proxy)
    if args.cmd == "get" and args.html:
        args.extra = (args.extra + ",html").lstrip(",")
    {"get": cmd_get, "meta": cmd_meta, "search": cmd_search, "url": cmd_url}[args.cmd](args)


if __name__ == "__main__":
    main()
