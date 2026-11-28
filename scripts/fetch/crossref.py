"""Bibliographic verification through the Crossref REST API (a different host from arXiv).

  python -I scripts/fetch/crossref.py search "Author Title words" [--rows 5]
  python -I scripts/fetch/crossref.py bib 10.1234/abc [10.5678/def ...]     # Crossref-generated BibTeX

Used to check volume / issue / pages / year / DOI of the references before they go into
papers/references.bib, since arXiv metadata often lacks the journal reference.
Requests are sequential with a >= --delay second gap and go through --proxy by default.
"""
import argparse
import json
import sys
import time
import urllib.parse
import urllib.request

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
import fetch_papers as fp  # noqa: E402  (shared: proxy opener, rate-limited GET, logging)

API = "https://api.crossref.org/works"


def brief(it):
    auth = "; ".join("%s %s" % (a.get("given", ""), a.get("family", "")) for a in it.get("author", []))
    year = (it.get("issued", {}).get("date-parts") or [[None]])[0][0]
    return {
        "doi": it.get("DOI"),
        "title": " ".join(it.get("title") or []),
        "authors": auth,
        "journal": " ".join(it.get("container-title") or []),
        "volume": it.get("volume"), "issue": it.get("issue"), "page": it.get("page"),
        "article-number": it.get("article-number"), "year": year,
        "type": it.get("type"),
    }


def show(b):
    print("doi    : %s" % b["doi"])
    print("title  : %s" % b["title"])
    print("authors: %s" % b["authors"])
    print("journal: %s  vol=%s no=%s pp=%s art=%s  year=%s  type=%s" % (
        b["journal"], b["volume"], b["issue"], b["page"], b["article-number"], b["year"], b["type"]))
    print()


def cmd_search(args):
    q = API + "?" + urllib.parse.urlencode({"query.bibliographic": args.query, "rows": args.rows,
                                            "select": "DOI,title,author,container-title,volume,issue,page,"
                                                      "article-number,issued,type"})
    st, body, err = fp.http_get(q, args.retries, args.delay)
    if st != "ok":
        print("SEARCH FAIL", args.query, err)
        return
    items = json.loads(body.decode("utf-8"))["message"]["items"]
    print("query: %s -> %d result(s)" % (args.query, len(items)))
    for it in items:
        show(brief(it))


def cmd_bib(args):
    for doi in args.dois:
        st, body, err = fp.http_get(API + "/" + urllib.parse.quote(doi) + "/transform/application/x-bibtex",
                                    args.retries, args.delay)
        print("--- %s" % doi)
        print(body.decode("utf-8", errors="replace") if st == "ok" else "FAIL " + str(err))


def main():
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--proxy", default="http://127.0.0.1:10808")
    ap.add_argument("--no-proxy", action="store_true")
    ap.add_argument("--delay", type=float, default=3.0)
    ap.add_argument("--retries", type=int, default=2)
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("search")
    s.add_argument("query")
    s.add_argument("--rows", type=int, default=5)
    b = sub.add_parser("bib")
    b.add_argument("dois", nargs="+")
    args = ap.parse_args()
    fp.build_opener(None if args.no_proxy else args.proxy)
    fp.TIMEOUT = 90
    {"search": cmd_search, "bib": cmd_bib}[args.cmd](args)


if __name__ == "__main__":
    main()
