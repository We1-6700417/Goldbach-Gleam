"""Numerically test explicit Mertens-type inequalities on a computable range (sieve, double precision).
Usage: mertens_check.py LIMIT   (sieve primes up to LIMIT)"""
import sys, math

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**7
sieve = bytearray([1]) * (N + 1)
sieve[0] = sieve[1] = 0
for i in range(2, int(N**0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
primes = [i for i in range(2, N + 1) if sieve[i]]
B = 0.2614972128476427837554268386086958590516   # Meissel-Mertens constant (reference value)
C = 0.261497                                       # literal constant used by the upper-bound children
LL = lambda x: math.log(math.log(x))
E10 = math.exp(10.0)
print("primes up to %d: %d ; e^10 = %.4f" % (N, len(primes), E10))


def scan(lo, kind):
    """kind 'up' : sum_{p<=P} 1/p  vs  log log P + C + 2/(sqrt P log P)
                 'upExact' : same but with exact M0 (registry form)
                 'lo' : log log P + M0 - 2.964e-6/log P  vs  sum_{p<P} 1/p   (just below P)"""
    S = 0.0
    viol = []
    worst = (-9.0, None, 0.0, 0.0)
    for p in primes:
        x = p + 1e-9
        if x > lo:
            if kind in ("up", "upExact"):
                dev = S + 1.0 / p - LL(x) - (C if kind == "up" else B)
                allow = 2.0 / (math.sqrt(x) * math.log(x))
            else:
                dev = LL(x) + B - S
                allow = 2964e-6 / math.log(x)
            v = dev - allow
            if v > 0:
                viol.append(p)
            if v > worst[0]:
                worst = (v, p, dev, allow)
        S += 1.0 / p
    return viol, worst


for kind, lo, label in (("up", E10, "child form (literal 0.261497), x > e^10"),
                        ("upExact", E10, "registry form (exact M0), x > e^10"),
                        ("up", 10**6, "child form, x > 1e6"),
                        ("lo", E10, "lower bound, x > e^10")):
    viol, worst = scan(lo, kind)
    n_range = sum(1 for p in primes if p > lo)
    print("\n[%s] %s" % (kind, label))
    if not viol:
        print("  no violation up to %d ; largest margin used: %.7f at p=%s (dev=%.7f allow=%.7f)" % (N, worst[0], worst[1], worst[2], worst[3]))
    else:
        print("  VIOLATIONS: %d of %d primes in range ; first p=%d ; last p=%d" % (len(viol), n_range, viol[0], viol[-1]))
        print("  largest excess: %.7f at p=%d (dev=%.7f, allow=%.7f)" % worst)


# where does the upper bound start holding for good, with exact M0?  (scan to 1e8 if asked)
def hold_point(lo, const):
    S = 0.0
    last = None
    for p in primes:
        x = p + 1e-9
        if x > lo:
            if S + 1.0 / p - LL(x) - const > 2.0 / (math.sqrt(x) * math.log(x)):
                last = p
        S += 1.0 / p
    return last


print("\nlast violating prime (exact M0, upper 2/(sqrt x log x)) up to %d: %s" % (N, hold_point(E10, B)))
print("max of dev over (1e6, 1e7] with exact M0:", "%.7f" % max((sum(1.0 / q for q in primes[:i + 1]) - LL(p + 1e-9) - B) for i, p in enumerate(primes) if p > 10**6 and p < 10**7 and i % 997 == 0))
