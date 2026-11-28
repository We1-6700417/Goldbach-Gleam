import sys, re
from html.parser import HTMLParser

SKIP = {"script", "style", "noscript", "svg"}
BLOCK = {"p", "div", "section", "article", "header", "footer", "nav", "ul", "ol", "li",
         "h1", "h2", "h3", "h4", "h5", "h6", "br", "tr", "table", "figure", "blockquote", "pre"}
VOID = {"br", "img", "input", "meta", "link", "hr", "source", "wbr"}

class P(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.out, self.skip, self.stack = [], 0, []
        self.title = ""
        self.in_title = False
    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "title": self.in_title = True
        if tag in SKIP: self.skip += 1
        if tag in ("h1","h2","h3","h4","h5","h6"):
            self.out.append("\n\n" + "#"*int(tag[1]) + " ")
        elif tag in BLOCK:
            self.out.append("\n")
        if tag == "li": self.out.append("- ")
        if tag == "a" and a.get("href"): self.stack.append(a["href"])
        if tag == "img":
            self.out.append("[img alt=%r src=%r]" % (a.get("alt"), a.get("src") or a.get("data-src")))
        if tag == "input":
            self.out.append("[input type=%r name=%r placeholder=%r]" % (a.get("type"), a.get("name"), a.get("placeholder")))
        if tag == "meta" and a.get("name") in ("description","keywords","author"):
            self.out.append("\n[meta %s: %s]" % (a.get("name"), a.get("content")))
    def handle_endtag(self, tag):
        if tag == "title": self.in_title = False
        if tag in SKIP and self.skip: self.skip -= 1
        if tag in BLOCK: self.out.append("\n")
        if tag == "a" and self.stack: self.out.append(" <%s>" % self.stack.pop())
    def handle_data(self, data):
        if self.in_title: self.title += data
        if self.skip: return
        d = re.sub(r"\s+", " ", data)
        if d.strip(): self.out.append(d)

p = P()
p.feed(open(sys.argv[1], encoding="utf-8", errors="replace").read())
text = "".join(p.out)
text = re.sub(r"[ \t]+\n", "\n", text)
text = re.sub(r"\n[ \t]+", "\n", text)
text = re.sub(r"\n{3,}", "\n\n", text)
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
print("TITLE:", p.title.strip())
print(text.strip())
