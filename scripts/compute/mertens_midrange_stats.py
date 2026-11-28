"""Per-prime statistics for the mid-range Mertens problem (pure Python, multiprocessing).

For x in the mid-range (exp(10) < x <= 10^12) write
    S(x)  = sum_{p<x} 1/p                      (the sum used by the desk task)
    d(x)  = S(x) - log log x - M0
    D(x)  = d(x) * sqrt(x) * log x             (normalised deviation; the task says
                                                D >= -2.964e-6*sqrt x  and  D <= 2)
    phi(x) = (x - theta(x)) / sqrt x
    delta(x) = (psi(x) - x) / sqrt x
Both S and theta are step functions; on a prime-free interval phi is increasing (when
theta < x) and d is decreasing, so every extremum is attained either just after a prime
(jump up of S / of theta) or just before the next one.  For every prime p we evaluate
  "+"  : at p just after the jump     (S = sum_{q<=p} 1/q, theta = theta(p))
  "-"  : at p just before the jump   (S = sum_{q<p} 1/q, theta = theta(p) - log p)
and keep, per bucket of width BUCKET in log x, the min / max of
  phi_plus, phi_minus, delta_plus, delta_minus, D_plus, D_minus.

Relations used later (see docs/findings/mertens-midrange-route.md):
  lower bound of the task at the integer x = p  <=>  D_minus(p) >= -2.964e-6 * sqrt(p)
  upper bound of the task at real x in (p, p+1) <=>  D_plus(p)  <= 2

Also stored: at the first prime after every point of a geometric grid (step GRID_STEP in
log x), and for every prime <= STORE_ALL:
    p, theta(p), S_inclusive(p) = sum_{q<=p} 1/q,  psi(p)-theta(p),
    sum_{q<=p} log q / q,  sum_{p^k <= p, k>=2} log p / p^k
(the last two give the vonMangoldt sum  A1(p) = sum_{n<=p} Lambda(n)/n).

Usage (pure python, no numpy needed):
    python mertens_midrange_stats.py N OUT_JSON [PROCS]
"""
import sys, os, math, time, json, bisect
from multiprocessing import Pool

M0 = 0.2614972128476427837554268386086958590516     # Meissel-Mertens constant (reference)
LO_LOG = 9.75          # collect statistics for log p > LO_LOG  (exp(10) = 10 exactly)
BUCKET = 0.25          # bucket width in log x
GRID_STEP = 0.005      # geometric-grid step in log x
SEG = 1 << 26          # sieve segment length (bytes)
STORE_ALL = 1_000_000  # keep every prime below this
E10 = math.exp(10.0)
ELOW = 2.964e-6

_base_cache = {}


def base_primes(limit):
    limit = int(limit)
    if limit not in _base_cache:
        sieve = bytearray(b'\x01') * (limit + 1)
        sieve[0:2] = b'\x00\x00'
        for i in range(2, math.isqrt(limit) + 1):
            if sieve[i]:
                sieve[i * i::i] = bytearray(len(range(i * i, limit + 1, i)))
        _base_cache[limit] = [i for i in range(2, limit + 1) if sieve[i]]
    return _base_cache[limit]


def sieve_segment(lo, hi, base):
    if lo < 2:
        lo = 2
    seg = bytearray(b'\x01') * (hi - lo)
    for p in base:
        if p * p >= hi:
            break
        start = max(p * p, ((lo + p - 1) // p) * p)
        if start < hi:
            seg[start - lo::p] = bytearray((hi - start + p - 1) // p)
    return seg


def primes_in(lo, hi, base):
    seg = sieve_segment(lo, hi, base)
    out = []
    pos = seg.find(1)
    ap = out.append
    while pos != -1:
        ap(lo + pos)
        pos = seg.find(1, pos + 1)
    return out


def perfect_powers(N, base):
    """(n, log p, log p / n) for n = p^k <= N, k >= 2, sorted by n."""
    out = []
    for p in base:
        lp = math.log(p)
        n = p * p
        while n <= N:
            out.append((n, lp, lp / n))
            n *= p
    out.sort()
    return out


# ----------------------------------------------------------------------------- phase 1
def phase1(args):
    lo, hi, blimit = args
    pr = primes_in(lo, hi, base_primes(blimit))
    return (lo, len(pr), math.fsum(math.log(p) for p in pr), math.fsum(1.0 / p for p in pr),
            math.fsum(1.0 / (p * p) for p in pr), math.fsum(1.0 / (p * p * p) for p in pr),
            math.fsum(math.log(p) / p for p in pr))


# ----------------------------------------------------------------------------- phase 2
def phase2(args):
    (lo, hi, blimit, th0, s0, hp0, grid, store_all, pp_start, slp0, hp10) = args
    base = base_primes(blimit)
    pr = primes_in(lo, hi, base)
    nb = int((math.log(hi) - LO_LOG) / BUCKET) + 3
    BIG = 1e300
    #                  phi+      phi-     delta+   delta-   D+       D-     slackLo slackUp
    mins = [BIG] * (8 * nb)
    maxs = [-BIG] * (8 * nb)
    amin = [0] * (8 * nb)
    amax = [0] * (8 * nb)
    cnt = [0] * nb
    th, cth, s, cs, csl, hp, hp1, slp = th0, 0.0, s0, 0.0, 0.0, hp0, hp10, slp0
    log, sqrt = math.log, math.sqrt
    b_lo = LO_LOG
    full = [] if store_all else None
    gre = []
    gi = 0
    ng = len(grid)
    pp = _pp_local
    # hp0 already contains every perfect power < lo, so start at the first one >= lo
    pp_pos = pp_start
    npp = len(pp)
    for p in pr:
        while pp_pos < npp and pp[pp_pos] <= p:
            hp += pp[pp_pos + 1]
            hp1 += pp[pp_pos + 2]
            pp_pos += 3
        lp = log(p)
        t = th + lp
        cth += lp - (t - th)
        th = t
        inv = 1.0 / p
        t = s + inv
        cs += inv - (t - s)
        s = t
        q = lp * inv
        t = slp + q
        csl += q - (t - slp)
        slp = t
        if lp > b_lo:
            sq = sqrt(p)
            u = lp / sq
            thc = th + cth
            sc = s + cs
            b = int((lp - b_lo) / BUCKET)
            dp = sc - log(lp) - M0
            Dp = dp * sq * lp
            Dm = Dp - u
            php = (p - thc) / sq
            phm = php + u
            delp = (thc + hp - p) / sq
            delm = delp - u
            slo = (Dm + ELOW * sq) / (sq * lp)
            sup = (2.0 - Dp) / (sq * lp)
            cnt[b] += 1
            o = 8 * b
            v = mins[o]
            if php < v:
                mins[o] = php; amin[o] = p
            v = maxs[o]
            if php > v:
                maxs[o] = php; amax[o] = p
            o += 1
            v = mins[o]
            if phm < v:
                mins[o] = phm; amin[o] = p
            v = maxs[o]
            if phm > v:
                maxs[o] = phm; amax[o] = p
            o += 1
            v = mins[o]
            if delp < v:
                mins[o] = delp; amin[o] = p
            v = maxs[o]
            if delp > v:
                maxs[o] = delp; amax[o] = p
            o += 1
            v = mins[o]
            if delm < v:
                mins[o] = delm; amin[o] = p
            v = maxs[o]
            if delm > v:
                maxs[o] = delm; amax[o] = p
            o += 1
            v = mins[o]
            if Dp < v:
                mins[o] = Dp; amin[o] = p
            v = maxs[o]
            if Dp > v:
                maxs[o] = Dp; amax[o] = p
            o += 1
            v = mins[o]
            if Dm < v:
                mins[o] = Dm; amin[o] = p
            v = maxs[o]
            if Dm > v:
                maxs[o] = Dm; amax[o] = p
            o += 1
            v = mins[o]
            if slo < v:
                mins[o] = slo; amin[o] = p
            v = maxs[o]
            if slo > v:
                maxs[o] = slo; amax[o] = p
            o += 1
            v = mins[o]
            if sup < v:
                mins[o] = sup; amin[o] = p
            v = maxs[o]
            if sup > v:
                maxs[o] = sup; amax[o] = p
        if store_all and p <= STORE_ALL:
            full.append((p, th + cth, s + cs, slp + csl))
        while gi < ng and p >= grid[gi]:
            gre.append((p, th + cth, s + cs, hp, slp + csl, hp1))
            gi += 1
    return (pr[-1] if pr else lo, th, cth, s, cs, hp, slp + csl, hp1, cnt, mins, maxs, amin, amax, gre, full)


_pp_local = []


def _init_pp(pp):
    global _pp_local
    _pp_local = pp


def main():
    N = int(float(sys.argv[1]))
    out_json = sys.argv[2]
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else max(1, min(16, os.cpu_count() - 2))
    t0 = time.time()
    blimit = math.isqrt(N) + 2
    base = base_primes(blimit)
    pp = perfect_powers(N, base)
    print("N = %d, base primes up to %d: %d, perfect powers (k>=2): %d  (%.1fs)" % (
        N, blimit, len(base), len(pp), time.time() - t0), flush=True)

    first = 101
    pr0 = [p for p in base if p < first]
    th_init = math.fsum(math.log(p) for p in pr0)
    s_init = math.fsum(1.0 / p for p in pr0)
    hp_init = math.fsum(lp for (n, lp, q) in pp if n < first)
    hp1_init = math.fsum(q for (n, lp, q) in pp if n < first)
    slp_init = math.fsum(math.log(p) / p for p in pr0)

    segs = []
    lo = first
    while lo <= N:
        hi = min(N + 1, lo + SEG)
        segs.append((lo, hi))
        lo = hi
    print("segments: %d x %d, procs = %d" % (len(segs), SEG, procs), flush=True)

    t1 = time.time()
    with Pool(procs) as pool:
        r1 = pool.map(phase1, [(lo, hi, blimit) for (lo, hi) in segs])
    print("phase 1 (exact segment sums) done: %.1fs, primes counted = %d" % (
        time.time() - t1, sum(r[1] for r in r1)), flush=True)

    # prefix sums across segments: each segment total is an exact fsum, and there are at
    # most a few hundred of them, so the cross-segment rounding is < 1e-5 even for theta.
    tasks = []
    th_list = [th_init]
    s_list = [s_init]; hp_list = [hp_init]; hp1_list = [hp1_init]; slp_list = [slp_init]
    P2 = math.fsum(1.0 / (p * p) for p in pr0); P3 = math.fsum(1.0 / (p * p * p) for p in pr0)
    for (lo, hi), r in zip(segs, r1):
        th_list.append(th_list[-1] + r[2])
        s_list.append(s_list[-1] + r[3])
        hp_list.append(hp_list[-1] + math.fsum(lp for (n, lp, q) in pp if lo <= n < hi))
        hp1_list.append(hp1_list[-1] + math.fsum(q for (n, lp, q) in pp if lo <= n < hi))
        slp_list.append(slp_list[-1] + r[6])
        P2 += r[4]; P3 += r[5]
    grid = []
    x = math.exp(LO_LOG)
    while x <= N * 1.0000001:
        grid.append(x)
        x = math.exp(math.log(x) + GRID_STEP)
    flat_pp = [v for triple in pp for v in triple]
    for i, ((lo, hi), r) in enumerate(zip(segs, r1)):
        g = [gx for gx in grid if lo <= gx < hi]
        pp_start = 3 * bisect.bisect_left(pp, (lo, -1.0, 0.0))
        tasks.append((lo, hi, blimit, th_list[i], s_list[i], hp_list[i], g,
                      lo <= STORE_ALL, pp_start, slp_list[i], hp1_list[i]))
    print("prefix: theta(N) ~ %.6f, S(N) ~ %.12f, hp(N) = psi(N)-theta(N) ~ %.6f" % (
        th_list[-1], s_list[-1], hp_list[-1]), flush=True)
    print("P(2) partial %.15f  P(3) partial %.15f  (tails < 1/(N log N))" % (P2, P3))

    t2 = time.time()
    with Pool(procs, initializer=_init_pp, initargs=(flat_pp,)) as pool:
        r2 = pool.map(phase2, tasks, chunksize=1)
    print("phase 2 done: %.1fs" % (time.time() - t2), flush=True)

    nb = int((math.log(N + 1) - LO_LOG) / BUCKET) + 3
    cnt = [0] * nb
    mins = [1e300] * (8 * nb)
    maxs = [-1e300] * (8 * nb)
    amin = [0] * (8 * nb)
    amax = [0] * (8 * nb)
    gridrec = []
    full = []
    for r in r2:
        c, mi, ma, ai, aa, gre, fu = r[8], r[9], r[10], r[11], r[12], r[13], r[14]
        for b in range(len(c)):
            cnt[b] += c[b]
        for o in range(len(mi)):
            if mi[o] < mins[o]:
                mins[o] = mi[o]; amin[o] = ai[o]
            if ma[o] > maxs[o]:
                maxs[o] = ma[o]; amax[o] = aa[o]
        gridrec.extend(gre)
        if fu:
            full.extend(fu)
    names = ["phi+", "phi-", "delta+", "delta-", "D+", "D-", "slackLo", "slackUp"]
    print()
    print("buckets of width %.2f in log x;  '+' = just after a prime, '-' = just before it" % BUCKET)
    print("%-22s %9s | %-23s | %-23s | %-23s | %-23s | %-23s | %-23s" % (
        "x-range", "primes", "phi+ min/max", "phi- min/max", "delta+ min/max",
        "delta- min/max", "D+ min/max", "D- min/max"))
    table = []
    for b in range(nb):
        if cnt[b] == 0:
            continue
        a = math.exp(LO_LOG + b * BUCKET)
        row = {"lo": a, "hi": math.exp(LO_LOG + (b + 1) * BUCKET), "count": cnt[b]}
        cells = []
        for j, nm in enumerate(names):
            o = 8 * b + j
            row[nm] = {"min": mins[o], "max": maxs[o], "argmin": amin[o], "argmax": amax[o]}
            if j < 6:
                cells.append("%.4f / %.4f" % (mins[o], maxs[o]))
        print("%-22s %9d | %s" % ("[%.4g, %.4g)" % (a, row["hi"]), cnt[b], " | ".join(cells)), flush=True)
        table.append(row)
    print()
    print("tightest points over all primes p with exp(10) < p <= N:")
    gmin = lambda j: min((row[names[j]]["min"], row[names[j]]["argmin"]) for row in table)
    gmax = lambda j: max((row[names[j]]["max"], row[names[j]]["argmax"]) for row in table)
    for j, nm in enumerate(names):
        print("   %-8s  global min %.6e at p = %d ;  global max %.6e at p = %d" % (
            nm, gmin(j)[0], gmin(j)[1], gmax(j)[0], gmax(j)[1]))
    print()
    print("D+ = d*sqrt(x)*log x just after p (upper bound needs D+ <= 2);")
    print("D- = same just before p (lower bound needs D- >= -2.964e-6*sqrt x, i.e. slackLo >= 0).")
    print("total time %.1fs" % (time.time() - t0))

    with open(out_json, "w", encoding="utf-8") as f:
        json.dump({"N": N, "M0": M0, "LO_LOG": LO_LOG, "BUCKET": BUCKET,
                   "theta_N": th_list[-1], "S_N": s_list[-1], "hp_N": hp_list[-1],
                   "base_primes": base, "perfect_powers": pp, "P2_partial": P2, "P3_partial": P3,
                   "buckets": table, "grid": gridrec, "full": full}, f)


if __name__ == "__main__":
    main()
