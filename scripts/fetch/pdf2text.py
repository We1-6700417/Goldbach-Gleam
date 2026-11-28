"""Extract text from a downloaded PDF with page markers (uses pypdf, see requirements.txt).

Run with the project venv Python in isolated mode, passing paths as arguments, never from inside
the directory holding the downloaded files:

  python -I scripts/fetch/pdf2text.py extract PAPER_PDF OUT_TXT      # whole paper -> OUT_TXT
  python -I scripts/fetch/pdf2text.py pages  PAPER_PDF FIRST [LAST]  # print pages FIRST..LAST (1-based)
  python -I scripts/fetch/pdf2text.py grep   TXT_FILE REGEX [CONTEXT_LINES]

The extracted text is derived data (our own output), so it belongs under papers/text/<arxiv-id>/,
never inside papers/pdf/<arxiv-id>/ which holds downloaded files only.
Every page is delimited by a line "=== PDF page k / N ===".
"""
import re
import sys
from pathlib import Path

import pypdf


def page_texts(pdf_path):
    reader = pypdf.PdfReader(str(pdf_path))
    return [p.extract_text() or "" for p in reader.pages]


def clean(t):
    t = t.replace("\u00ad", "").replace("\ufb01", "fi").replace("\ufb02", "fl")
    t = re.sub(r"[ \t]+\n", "\n", t)
    return t


def cmd_extract(args):
    src, dst = Path(args[0]), Path(args[1])
    pages = page_texts(src)
    dst.parent.mkdir(parents=True, exist_ok=True)
    with open(dst, "w", encoding="utf-8") as f:
        f.write("# extracted from %s (%d pages)\n" % (src.name, len(pages)))
        for k, t in enumerate(pages, 1):
            f.write("\n=== PDF page %d / %d ===\n" % (k, len(pages)))
            f.write(clean(t))
    print("wrote %s (%d pages, %d chars)" % (dst, len(pages), sum(len(t) for t in pages)))


def cmd_pages(args):
    src = Path(args[0])
    first = int(args[1])
    last = int(args[2]) if len(args) > 2 else first
    pages = page_texts(src)
    for k in range(first, min(last, len(pages)) + 1):
        print("\n=== PDF page %d / %d ===" % (k, len(pages)))
        print(clean(pages[k - 1]))


def cmd_grep(args):
    path, pat = Path(args[0]), re.compile(args[1], re.I)
    ctx = int(args[2]) if len(args) > 2 else 2
    lines = open(path, encoding="utf-8").read().split("\n")
    page, hits = 0, 0
    for i, line in enumerate(lines):
        m = re.match(r"=== PDF page (\d+) /", line)
        if m:
            page = int(m.group(1))
        if pat.search(line):
            hits += 1
            print("--- p.%d (line %d)" % (page, i + 1))
            for j in range(max(0, i - ctx), min(len(lines), i + ctx + 1)):
                print("  " + lines[j][:400])
    print("%d hit(s) for /%s/ in %s" % (hits, args[1], path.name))


def main():
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    if len(sys.argv) < 3:
        print(__doc__)
        sys.exit(1)
    {"extract": cmd_extract, "pages": cmd_pages, "grep": cmd_grep}[sys.argv[1]](sys.argv[2:])


if __name__ == "__main__":
    main()
