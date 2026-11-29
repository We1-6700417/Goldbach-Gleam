"""Independent numerical check of the finite explicit statements on the desk (theta / psi up to 1e8).
Pure Python (bytearray sieve); about a minute for 1e8.

    python explicit_finite_check.py [LIMIT]

Checks (exact prime sieving, double-precision logs; the margins are so large that rounding is irrelevant):
  92f50977  theta(2^25) <= 33550426 and theta(x) <= x - 0.23 sqrt(x) for 1e6 <= x <= 2^25
  3627ce5a  theta(2^26) - theta(2^25) <= 67100616 - 33550426 and
            theta(x) - theta(2^25) <= x - 0.23 sqrt(x) - 33550426 for 2^25 <= x <= 2^26
  91daeb7e  the same inequality for 2^26 <= x <= 1e8
  72976370  |psi(x) - x| <= 0.94 sqrt(x) for 1e6 <= x <= 1e8
Between jumps x - theta(x) increases with slope 1 and psi(x) - x decreases with slope -1, so (x - theta)/sqrt x
is minimised just after a prime jump, (psi - x)/sqrt x is maximised just after and minimised just before a
jump at a prime power.  The script evaluates exactly those points and prints the tightest margins.
"""
import math
import re
import sys
import time

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
LIMIT = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 8
t0 = time.time()

# --- sieve of all integers up to LIMIT ---
sieve = bytearray(b"\x01") * (LIMIT + 1)
sieve[0:2] = b"\x00\x00"
for p in range(2, int(LIMIT ** 0.5) + 1):
    if sieve[p]:
        sieve[p * p::p] = b"\x00" * len(range(p * p, LIMIT + 1, p))
ONE = b"\x01"
primes = [m.start() for m in re.finditer(ONE, sieve)]
print(f"primes up to {LIMIT:g}: {len(primes)}  ({time.time() - t0:.1f}s)")

# --- theta at each prime (cumulative) ---
th = [0.0] * len(primes)
acc = 0.0
for i, p in enumerate(primes):
    acc += math.log(p)
    th[i] = acc
print(f"theta up to {LIMIT:g} done ({time.time() - t0:.1f}s)")


def theta(x):
    """theta(x) for an integer x."""
    k = bisect_right(primes, x)
    return th[k - 1] if k else 0.0


from bisect import bisect_right, bisect_left  # noqa: E402  (kept next to its only use)

P25, P26 = 2 ** 25, 2 ** 26
th25, th26 = theta(P25), theta(P26)
print(f"\ntheta(2^25) = {th25:.3f}   desk bound 33550426, margin {33550426 - th25:.3f}")
print(f"theta(2^26) = {th26:.3f}   theta(2^26)-theta(2^25) = {th26 - th25:.3f}, "
      f"desk bound {67100616 - 33550426}, margin {67100616 - 33550426 - (th26 - th25):.3f}")


def theta_margin(a, b, label):
    """min over x in [a, b] of (x - theta x)/sqrt x and of x - theta x - 0.23 sqrt x."""
    i0, i1 = bisect_left(primes, a), bisect_right(primes, b)
    best, best_abs, where, where_abs = float("inf"), float("inf"), a, a
    left = (a - theta(a)) / math.sqrt(a)
    if left < best:
        best, where = left, a
    for i in range(i0, i1):
        p = primes[i]
        v = (p - th[i]) / math.sqrt(p)
        if v < best:
            best, where = v, p
        w = p - th[i] - 0.23 * math.sqrt(p)
        if w < best_abs:
            best_abs, where_abs = w, p
    print(f"{label}: min of (x - theta x)/sqrt x on [{a:g},{b:g}] = {best:.5f} at x -> {where:g}   "
          f"(need >= 0.23, slack {best - 0.23:.5f})")
    print(f"          min of (x - theta x - 0.23 sqrt x) = {best_abs:.1f} at x -> {where_abs:g}")


theta_margin(10 ** 6, P25, "92f50977")
theta_margin(P25, P26, "3627ce5a")
theta_margin(P26, LIMIT, "91daeb7e")

# --- psi at prime powers q = p^k, 1e6 <= q <= 1e8 ---
jumps = []           # (q, Lambda q)
for p in primes:
    q = p * p
    while q <= LIMIT:
        jumps.append((q, math.log(p)))
        q *= p
jumps.sort()
print(f"\nprime powers up to {LIMIT:g}: {len(jumps)}")
psi = theta(1)  # placeholder; psi jumps are accumulated from scratch over prime powers below
# psi(x) = sum_{p <= x} log p + sum_{p^k <= x, k >= 2} log p = theta(x) + sum of extra powers; accumulate the
# extra powers in order and add theta at the running point.
up_best, up_at, dn_best, dn_at, slack_abs = -float("inf"), 0, float("inf"), 0, float("inf")
extra = 0.0
for q, lam in jumps:
    if q < 10 ** 6:
        extra += lam
        continue
    if q > LIMIT:
        break
    base = theta(q) + extra          # psi just after the jump at q
    before = base - lam              # psi just before the jump at q
    r = math.sqrt(q)
    if (base - q) / r > up_best:
        up_best, up_at = (base - q) / r, q
    if (before - q) / r < dn_best:
        dn_best, dn_at = (before - q) / r, q
    slack_abs = min(slack_abs, 0.94 * r - abs(base - q), 0.94 * r - abs(before - q))
    extra += lam
print(f"72976370 on [1e6, 1e8]: max (psi-x)/sqrt x = {up_best:.5f} at q -> {up_at}, "
      f"min (psi-x)/sqrt x = {dn_best:.5f} at q -> {dn_at}   (need within +-0.94)")
print(f"          smallest absolute slack 0.94 sqrt x - |psi - x| = {slack_abs:.1f}")
print(f"done ({time.time() - t0:.1f}s)")
