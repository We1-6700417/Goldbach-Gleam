import sys, json
sys.stdout.reconfigure(encoding="utf-8", errors="replace")

def peek(v, depth=0, maxdepth=4, maxlist=4, indent=0):
    pad = "  " * indent
    if isinstance(v, dict):
        if depth >= maxdepth:
            print(pad + "{...%d keys}" % len(v)); return
        for k, x in v.items():
            if isinstance(x, (dict, list)):
                n = len(x)
                print(pad + "%s: %s[%d]" % (k, type(x).__name__, n))
                peek(x, depth + 1, maxdepth, maxlist, indent + 1)
            else:
                print(pad + "%s: %s" % (k, short(x)))
    elif isinstance(v, list):
        if depth >= maxdepth:
            print(pad + "[...%d items]" % len(v)); return
        shown = v[:maxlist]
        if shown and all(not isinstance(i, (dict, list)) for i in shown):
            print(pad + json.dumps(v[:12], ensure_ascii=False) + (" ..." if len(v) > 12 else ""))
            return
        for i, x in enumerate(shown):
            if isinstance(x, (dict, list)):
                print(pad + "- [%d] %s[%d]" % (i, type(x).__name__, len(x)))
                peek(x, depth + 1, maxdepth, maxlist, indent + 1)
            else:
                print(pad + "- " + short(x))
        if len(v) > maxlist:
            print(pad + "- ... (%d more)" % (len(v) - maxlist))

def short(x):
    s = x if isinstance(x, str) else json.dumps(x, ensure_ascii=False)
    s = s.replace("\n", " ")
    return s if len(s) <= 260 else s[:260] + " …(%d chars)" % len(s)

path = sys.argv[1]
maxdepth = int(sys.argv[2]) if len(sys.argv) > 2 else 4
maxlist = int(sys.argv[3]) if len(sys.argv) > 3 else 4
peek(json.load(open(path, encoding="utf-8")), 0, maxdepth, maxlist)
