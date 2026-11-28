"""Print interpreter identity and test TLS verification against a host. Usage: ssltest.py HOST"""
import sys, ssl, socket, urllib.request

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
host = sys.argv[1]
print("  executable :", sys.executable)
print("  platform   :", sys.platform, "| version:", sys.version.split()[0])
print("  OpenSSL    :", ssl.OPENSSL_VERSION)
print("  default CA :", ssl.get_default_verify_paths().cafile, "|", ssl.get_default_verify_paths().capath)
print("  win store  :", "yes" if hasattr(ssl, "enum_certificates") else "no (not a native Windows build)")
try:
    req = urllib.request.Request("https://%s/api/overview?lang=zh" % host, headers={"Accept": "application/json", "User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=90) as r:
        body = r.read()
    print("  urllib     : OK status=%s bytes=%d" % (r.status, len(body)))
except Exception as e:
    print("  urllib     : FAIL", repr(e)[:230])
