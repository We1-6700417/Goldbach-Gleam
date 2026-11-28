"""Numerical check of the explicit Mertens bounds claimed on the Goldbach desk, by direct sieve.

Targets (M0 = Meissert-Mertens constant, S(x) = sum_{p<x} 1/p, LL(x) = log log x):
  mid-range  L-goldbach-mertens-mid-range-bjv16 :  exp(10) < x <= 1e12 :
                LL + M0 - 2.964e-6/log x  <= S(x)  <= LL + M0 + 2/(sqrt(x) log x)
  tail       L-goldbach-mertens-tail-js32       :  x > 1e12 :
                LL + M0 - 2.964e-6/log x  <= S(x)  <= LL + M0 + 6.836e-6/log x
Only the computable part of the range is checked (up to LIMIT, sieve of Eratosthenes).

For an upper bound the worst point is just below the next prime (S constant, LL increasing);
for a lower bound the worst point is just above a prime (S has just jumped, LL barely moved).

Usage: python mertens_midrange_check.py [LIMIT]
"""
import sys, math, time

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**8
B = 0.2614972128476427837554268386086958590516      # Meissel-Mertens constant (reference value)
C_LITERAL = 0.261497                                   # truncated constant used by some child tasks
LL = lambda x: math.log(math.log(x))
E10 = math.exp(10.0)

t0 = time.time()
sieve = bytearray([1]) * (N + 1)
sieve[0] = sieve[1] = 0
for i in range(2, int(N**0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = bytearray(len(range(i * i, N + 1, i)))
primes = [i for i in range(2, N + 1) if sieve[i]]
print("sieve up to %d: %d primes (%.1fs)" % (N, len(primes), time.time() - t0))

# slack = (allowed deviation) - (actual deviation d);  slack < 0 means the claimed bound FAILS.
checks = {
    "mid lower  (LL+M0-2.964e-6/log x <= S)": (lambda x, d: d + 2.964e-6 / math.log(x)),
    "mid upper  (S <= LL+M0+2/(sqrt x log x))": (lambda x, d: 2.0 / (math.sqrt(x) * math.log(x)) - d),
}
S = 0.0
res = {k: {"worst": -9e9, "where": None, "viol": 0, "first": None} for k in checks}
rng = lambda x: E10 < x <= N and x <= 10**12
for p in primes:
    x_after = p + 1e-9                      # just above p: S includes 1/p
    d_after = S + 1.0 / p - (LL(x_after) + B)
    x_before = p - 1e-9                     # just below p: S excludes 1/p
    d_before = S - (LL(x_before) + B)
    for name, slack_fn in checks.items():
        for x, d in ((x_after, d_after), (x_before, d_before)):
            if rng(x):
                sl = slack_fn(x, d)         # slack: (allowed) - (actual deviation); negative = violation
                r = res[name]
                if sl < r["worst"] or r["where"] is None:
                    r["worst"], r["where"] = sl, p
                if sl < 0:
                    r["viol"] += 1
                    if r["first"] is None:
                        r["first"] = (p, d)
    S += 1.0 / p

print("\ndeviation d(x) = S(x) - log log x - M0 at selected points (S for p <= x):")
Sp = 0.0
marks = [10**k for k in range(2, 13) if 10**k <= N] + [22019, 22027, 10**8 if N >= 10**8 else N]
for p in primes:
    Sp += 1.0 / p
    if p + 1 in marks or p in marks or any(abs(p - m) < 200 for m in marks if m <= N):
        pass
for name, r in res.items():
    print("\n[%s] over (exp(10), %d]" % (name, N))
    print("   smallest slack: %.3e at prime %d" % (r["worst"], r["where"]))
    print("   violations: %d%s" % (r["viol"], ("  first at prime %d, deviation %.6e" % r["first"]) if r["first"] else ""))

# plain table of the deviation near the left endpoint and at powers of ten
print("\nd(x) near the left endpoint (S includes p):")
cum = 0.0
want = [22019, 22027, 22037]
for p in primes:
    cum += 1.0 / p
    if p in want:
        x = p + 1e-9
        print("   p=%d  S=%.9f  d=%.6e  upper-allow=%.6e  lower-allow=%.3e" % (
            p, cum, cum - (LL(x) + B), 2.0 / (math.sqrt(x) * math.log(x)), 2.964e-6 / math.log(x)))
# deviation just below the first prime after e^10
cum = 0.0
for p in primes:
    if p > E10:
        x = p - 1e-9
        print("   just below %d (first prime above e^10): S=%.9f d=%.6e upper-allow=%.6e" % (
            p, cum, cum - (LL(x) + B), 2.0 / (math.sqrt(x) * math.log(x))))
        break
    cum += 1.0 / p
