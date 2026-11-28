"""Numerical profile of the Chebyshev functions theta and psi on [30000, LIMIT] by direct sieve.

Definitions (identical to Mathlib's Chebyshev.theta / Chebyshev.psi):
    theta(x) = sum_{p <= x} log p                       (p prime)
    psi(x)   = sum_{p^k <= x} log p = sum_{n <= x} Lambda(n)
              (each pair (p, k) with p^k <= x contributes log p, i.e. Lambda(p^k) = log p)
    psi(x) = sum_{k >= 1} theta(x^(1/k)),   psi(x) - theta(x) = sum_{k >= 2} theta(x^(1/k))

Checked here (LIMIT = N):
    1. |theta(x) - x| <= 3.9252 sqrt(x) on [30000, N]                 (target task, all real x)
    2. the same on [30000, 10^6] + a literal scan of every integer     (premise T2)
    3. |psi(x) - x|   <= 0.94   sqrt(x) on [10^6, N]                  (premise T1, all real x)
    4. psi(x) - theta(x) <= log 4 (sqrt x + x^(1/3) + x^(1/5) + x^(1/7)) and <= 1.56 sqrt(x) on [10^6, N]
    5. table of theta, psi at powers of ten

Why jump points suffice for all REAL x.  theta and psi are step functions, constant between consecutive
jump points (primes for theta; primes and prime powers for psi).  On an interval [a, b) where the function
is constant = c, the map x -> (x - c)/sqrt(x) = sqrt(x) - c/sqrt(x) is strictly increasing and
x -> (c - x)/sqrt(x) is strictly decreasing.  Hence
    the supremum of (x - theta(x))/sqrt(x) on [a, b)  is approached as x -> b^-   ("before" the jump b)
    the maximum of (theta(x) - x)/sqrt(x) on [a, b]  is attained at x = a        ("after" the jump a)
On the integer grid replace b^- by b - 1.  Every prime / prime power in the range is checked in both
positions, plus the interval endpoints.  For item 4 the right-hand sides are increasing while
psi - theta is constant between prime powers, so the check is at each prime power p^k (k >= 2).

A literal scan of every integer in [30000, SCAN_LIMIT] is run as an independent cross-check.

Summation: running sums use Neumaier compensated addition (error independent of the number of terms);
the values in the data table are recomputed with math.fsum (block wise, exactly rounded) as a control.

Usage: python theta_psi_profile.py [LIMIT] [--scan-limit M]
       (LIMIT, M accept integers or scientific notation such as 1e9; default LIMIT = 1e8, M = min(LIMIT, 1e8))
"""
import sys, math, time
from array import array

sys.stdout.reconfigure(encoding="utf-8", errors="replace")

X0, X1 = 30000, 10**6                 # target lower end; T1 lower end = T2 upper end
C_T, C_P, C_PT = 3.9252, 0.94, 1.56   # constants of the three statements
LOG4 = math.log(4.0)
MARKS = (30000, 10**5, 10**6, 10**7, 10**8, 10**9)
BLOCK = 1 << 20                       # primes per fsum block


def parse_num(s):
    return int(float(s))


def parse_args(argv):
    n, scan = 10**8, None
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--scan-limit":
            scan = parse_num(argv[i + 1]); i += 2
        elif a.startswith("--scan-limit="):
            scan = parse_num(a.split("=", 1)[1]); i += 1
        elif a in ("-h", "--help"):
            print(__doc__); sys.exit(0)
        else:
            n = parse_num(a); i += 1
    return n, scan


def sieve_of(n):
    """bytearray s with s[i] = 1 iff i is prime, 0 <= i <= n (sieve of Eratosthenes)."""
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return s


def iroot(n, k):
    """floor(n^(1/k)) for integers n >= 0, k >= 1, exact."""
    if k == 1 or n < 2:
        return n
    r = int(round(n ** (1.0 / k)))
    while r ** k > n:
        r -= 1
    while (r + 1) ** k <= n:
        r += 1
    return r


def nadd(s, c, x):
    """One step of Neumaier compensated summation: returns (s', c') with s' + c' = s + c + x."""
    t = s + x
    if abs(s) >= abs(x):
        c += (s - t) + x
    else:
        c += (x - t) + s
    return t, c


def build_tables(sv, hpp, M):
    """theta_arr[n] = theta(n), psi_arr[n] = psi(n) for 0 <= n <= M (compensated sums)."""
    th = array("d", bytes(8 * (M + 1)))
    ps = array("d", bytes(8 * (M + 1)))
    lam_of = {q: math.log(p) for (q, k, p) in hpp if q <= M}      # Lambda(p^k) = log p
    T = c = P = pc = 0.0
    for n in range(2, M + 1):
        lam = 0.0
        if sv[n] == 1:                              # prime (2 marks a prime power p^k, k >= 2)
            lam = math.log(n)
            T, c = nadd(T, c, lam)
        elif n in lam_of:
            lam = lam_of[n]
        if lam:
            P, pc = nadd(P, pc, lam)
        th[n] = T + c
        ps[n] = P + pc
    return th, ps


class Tr:
    """Running maximum (value, location)."""
    def __init__(self):
        self.v = -math.inf
        self.x = None

    def upd(self, v, x):
        if v > self.v:
            self.v, self.x = v, x


class TrMin:
    """Running minimum (value, location)."""
    def __init__(self):
        self.v = math.inf
        self.x = None

    def upd(self, v, x):
        if v < self.v:
            self.v, self.x = v, x


def literal_scan(sv, lo, hi, theta_before, S_before, hlogs):
    """Scan every integer x in [lo, hi] literally.

    sv[x] == 1 for primes, 2 for prime powers p^k (k >= 2), 0 otherwise; hlogs = Lambda(p^k) = log p of the
    prime powers in [lo, hi] in increasing order; theta_before = theta(lo - 1) and
    S_before = psi(lo - 1) - theta(lo - 1).  Returns ({name: [max value, argmax x]}, {name: violation count}).
    """
    log, sqrt = math.log, math.sqrt
    T, c, S = theta_before, 0.0, S_before
    j = 0
    names = ("th_xmT", "th_Tmx", "t2_xmT", "t2_Tmx", "psi_xmP", "psi_Pmx", "pt")
    R = {name: [-math.inf, 0] for name in names}
    cnt = dict.fromkeys(names, 0)
    for x in range(lo, hi + 1):
        v = sv[x]
        if v:
            if v == 1:
                l = log(x); t = T + l; c += (T - t) + l; T = t
            else:
                S += hlogs[j]; j += 1
        sx = sqrt(x)
        f = (x - T - c) / sx          # (x - theta(x)) / sqrt(x)
        e = -f                        # (theta(x) - x) / sqrt(x)
        if f > R["th_xmT"][0]:
            R["th_xmT"] = [f, x]
        if f > C_T:
            cnt["th_xmT"] += 1
        if e > R["th_Tmx"][0]:
            R["th_Tmx"] = [e, x]
        if e > C_T:
            cnt["th_Tmx"] += 1
        if x <= X1:
            if f > R["t2_xmT"][0]:
                R["t2_xmT"] = [f, x]
            if f > C_T:
                cnt["t2_xmT"] += 1
            if e > R["t2_Tmx"][0]:
                R["t2_Tmx"] = [e, x]
            if e > C_T:
                cnt["t2_Tmx"] += 1
        if x >= X1:
            g = (x - T - c - S) / sx  # (x - psi(x)) / sqrt(x)
            h = -g                    # (psi(x) - x) / sqrt(x)
            if g > R["psi_xmP"][0]:
                R["psi_xmP"] = [g, x]
            if g > C_P:
                cnt["psi_xmP"] += 1
            if h > R["psi_Pmx"][0]:
                R["psi_Pmx"] = [h, x]
            if h > C_P:
                cnt["psi_Pmx"] += 1
            r = S / sx                # (psi(x) - theta(x)) / sqrt(x)
            if r > R["pt"][0]:
                R["pt"] = [r, x]
            if r > C_PT:
                cnt["pt"] += 1
    return R, cnt


def psi_le_chain(x):
    """Bound on psi(x) - theta(x)/... obtained from the Costa-Pereira upper bound
    psi x - theta x <= psi(x^1/2) + psi(x^1/3) + psi(x^1/5) and Chebyshev.psi_le
    (psi t <= log 4 * t + 2 * sqrt t * log t):  B(x) = sum_{k in {2,3,5}} [log 4 x^(1/k) + 2 x^(1/2k) log x / k]."""
    lx = math.log(x)
    return ((LOG4 * x ** 0.5 + x ** 0.25 * lx) + (LOG4 * x ** (1.0 / 3) + 2.0 * x ** (1.0 / 6) * lx / 3.0)
            + (LOG4 * x ** 0.2 + 2.0 * x ** 0.1 * lx / 5.0))


def fmt(v):
    return "%.10g" % v


def main():
    N, scan_limit = parse_args(sys.argv[1:])
    if scan_limit is None:
        scan_limit = min(N, 10**8)
    scan_limit = min(max(scan_limit, X0), N)
    has_t1 = X1 <= N
    P = print
    t_start = time.time()

    def row(cells):
        P("| " + " | ".join(cells) + " |")

    def where(x, kind="at"):
        if isinstance(x, tuple):
            return "x = %d（区间端点）" % x[1]
        if kind == "before":
            return "x → %d⁻" % x
        return "x = %d" % x

    def verdict(nviol):
        return "成立" if nviol == 0 else "**不成立**"

    def margin(v, bound):
        m = bound - v
        return fmt(m) if m >= 0 else "−" + fmt(-m)

    # ================================================================ sieve
    t0 = time.time()
    sv = sieve_of(N)
    t_sieve = time.time() - t0

    # higher prime powers p^k, k >= 2
    hpp = []
    M = math.isqrt(N)
    q = 2
    while q >= 0 and q <= M:
        qq, k = q * q, 2
        while qq <= N:
            hpp.append((qq, k, q))
            qq *= q
            k += 1
        q = sv.find(1, q + 1)
    hpp.sort()
    for qq, k, pp in hpp:
        sv[qq] = 2                      # mark prime powers p^k (k >= 2) for the literal scan
    hq = [t[0] for t in hpp]
    hl = [math.log(t[2]) for t in hpp]              # Lambda(p^k) = log p: the jump of psi at p^k
    nh = len(hpp)
    n_sq = sum(1 for t in hpp if t[1] == 2)
    th_arr, ps_arr = build_tables(sv, hpp, M)

    # ================================================================ main pass over the primes
    t0 = time.time()
    log, sqrt = math.log, math.sqrt
    T = math.fsum([math.log(2), math.log(3), math.log(5)])
    c = 0.0
    pending = array("d", [math.log(2), math.log(3), math.log(5)])
    blocks = []
    npend = 3
    nprimes = 3
    S = Sc = 0.0
    j = 0
    B1 = [-math.inf, 0]; A1 = [-math.inf, 0]; C1 = [-math.inf, 0]      # theta on [X0, N]
    B2 = [-math.inf, 0]; A2 = [-math.inf, 0]; C2 = [-math.inf, 0]      # theta on [X0, X1] (T2)
    PB = [-math.inf, 0]; PA = [-math.inf, 0]; PC = [-math.inf, 0]      # psi on [X1, N] (T1)
    PT = Tr(); L4 = TrMin(); CPm = TrMin(); PLs = TrMin(); PLr = Tr()  # psi - theta on [X1, N]
    v1 = [0, 0, 0]; v2 = [0, 0, 0]; v3 = [0, 0, 0]; v4 = [0, 0, 0, 0]
    table = {}
    marks = [x for x in MARKS if x < N]     # N itself is filled in after the loop
    mi = 0
    # per-decade profile: [30000, 10^5), [10^5, 10^6), ..., [10^9, 10^10)
    THR = [10**5, 10**6, 10**7, 10**8, 10**9, 10**10]
    nd = len(THR)
    decB = [[-math.inf, 0] for _ in range(nd)]      # max (x - theta)/sqrt x at p^-
    decA = [[-math.inf, 0] for _ in range(nd)]      # max (theta - x)/sqrt x at p
    decPB = [[-math.inf, 0] for _ in range(nd)]     # max (x - psi)/sqrt x at q^-
    decPA = [[-math.inf, 0] for _ in range(nd)]     # max (psi - x)/sqrt x at q
    decPT = [[-math.inf, 0] for _ in range(nd)]     # max (psi - theta)/sqrt x at prime powers
    decNP = [0] * nd                                # primes per decade
    decNQ = [0] * nd                                # jump points (primes + prime powers) per decade, >= X1
    di = dj = 0
    n_th_gt = 0                                     # primes p >= X0 with theta(p) > p
    HB0, HBW, NB = 0.0, 0.25, 8                     # histogram of (p - theta(p^-))/sqrt p, bins of width HBW
    histB = [0] * (NB + 2)                          # bin 0: < HB0, bins 1..NB, bin NB+1: >= HB0 + NB*HBW
    HP0, HPW, NPB = -1.0, 0.125, 16                 # histogram of (psi(q) - q)/sqrt q at jump points q
    histP = [0] * (NPB + 2)
    recB, recPA, recPB = [], [], []                 # record highs (successive maxima) of the ratios
    SL1 = [math.inf, 0]; SL1b = [math.inf, 0]       # min of C_T sqrt p - |p - theta| : before p^- / at p, [X0, N]
    SL2 = [math.inf, 0]; SL2b = [math.inf, 0]       # the same on the T2 range [X0, X1]
    # the same divided by the number of primes entering theta at that point (= largest admissible error per log p)
    SQ1 = [math.inf, 0]; SQ1b = [math.inf, 0]; SQ2 = [math.inf, 0]; SQ2b = [math.inf, 0]
    G1 = [0, 0]; G2 = [0, 0]                        # largest prime gap (gap, p): [X0, N] / T2 range
    pprev = 5

    def psi_checks(q, Sq):
        """psi - theta checks at x = q, where (psi - theta)(q) = Sq (the jump at q has been added)."""
        sq = sqrt(q)
        r = Sq / sq
        PT.upd(r, q)
        if Sq > C_PT * sq:
            v4[1] += 1
        sl = LOG4 * (sq + q ** (1.0 / 3) + q ** 0.2 + q ** (1.0 / 7)) - Sq
        if sl < 0:
            v4[0] += 1
        L4.upd(sl, q)
        cp = ps_arr[iroot(q, 2)] + ps_arr[iroot(q, 3)] + ps_arr[iroot(q, 5)]   # Costa-Pereira upper bound
        if cp < Sq:
            v4[2] += 1
        CPm.upd(cp - Sq, q)
        b = psi_le_chain(q)                                                  # from Chebyshev.psi_le
        if b < Sq:
            v4[3] += 1
        PLs.upd(b - Sq, q)
        PLr.upd(b / sq, q)
        return r

    def psi_point(q, lq, Tb, Sb):
        """psi checks at a jump point q (jump lq): before q, at q, and on the integer grid at q - 1.
        Returns ((q - psi(q^-))/sqrt q, (psi(q) - q)/sqrt q)."""
        sq = sqrt(q)
        b = (q - Tb - Sb) / sq
        if b > PB[0]:
            PB[0], PB[1] = b, q
            recPB.append((q, b))
        if b > C_P:
            v3[0] += 1
        a = (Tb + Sb + lq - q) / sq
        if a > PA[0]:
            PA[0], PA[1] = a, q
            if a > 0.0:
                recPA.append((q, a))
        if a > C_P:
            v3[1] += 1
        ci = (q - 1 - Tb - Sb) / sqrt(q - 1)
        if ci > PC[0]:
            PC[0], PC[1] = ci, q - 1
        if ci > C_P:
            v3[2] += 1
        return b, a

    def psi_profile(idx, q, b, a, r):
        """per-decade trackers and histogram for psi quantities (idx = decade index of q)."""
        decNQ[idx] += 1
        d = decPB[idx]
        if b > d[0]:
            d[0], d[1] = b, q
        d = decPA[idx]
        if a > d[0]:
            d[0], d[1] = a, q
        if r > decPT[idx][0]:
            decPT[idx][0], decPT[idx][1] = r, q
        k = int((a - HP0) / HPW)
        if k < 0:
            k = 0
        elif k > NPB:
            k = NPB
        histP[k + 1] += 1

    p = 7
    while p >= 0 and p <= N:
        while j < nh and hq[j] < p:                  # prime powers between the previous prime and p
            lq = hl[j]
            if hq[j] >= X1:
                Tb = T + c
                while hq[j] >= THR[dj]:
                    dj += 1
                b_, a_ = psi_point(hq[j], lq, Tb, S + Sc)
                psi_profile(dj, hq[j], b_, a_, psi_checks(hq[j], S + Sc + lq))
            S, Sc = nadd(S, Sc, lq)
            j += 1
        while mi < len(marks) and p > marks[mi]:      # p is the first prime above marks[mi]
            X = marks[mi]
            th_exact = math.fsum(blocks + [math.fsum(pending)])
            S_exact = math.fsum([hl[i] for i in range(j) if hq[i] <= X])
            table[X] = dict(theta=th_exact, psi=th_exact + S_exact, theta_run=T + c, pi=nprimes, S=S_exact)
            mi += 1
        l = log(p)
        if p >= X0:
            Tb = T + c
            s = sqrt(p)
            bP = (p - Tb) / s                        # x -> p^-
            if bP > B1[0]:
                B1[0], B1[1] = bP, p
                recB.append((p, bP))
            if bP > C_T:
                v1[0] += 1
            sl_ = s * (C_T - bP)                     # absolute slack C_T*sqrt(p) - (p - theta(p^-))
            if sl_ < SL1[0]:
                SL1[0], SL1[1] = sl_, p
            w = sl_ / nprimes                        # nprimes = number of primes < p, those entering theta(p^-)
            if w < SQ1[0]:
                SQ1[0], SQ1[1] = w, p
            g = p - pprev
            if g > G1[0]:
                G1[0], G1[1] = g, p
            cP = (p - 1 - Tb) / sqrt(p - 1)          # x = p - 1 (integer grid)
            if cP > C1[0]:
                C1[0], C1[1] = cP, p - 1
            if cP > C_T:
                v1[2] += 1
            t = T + l; c += (T - t) + l; T = t
            aT = (T + c - p) / s                     # x = p
            if aT > A1[0]:
                A1[0], A1[1] = aT, p
            if aT > C_T:
                v1[1] += 1
            sl_b = s * (C_T - aT)                    # absolute slack C_T*sqrt(p) - (theta(p) - p)
            if sl_b < SL1b[0]:
                SL1b[0], SL1b[1] = sl_b, p
            w = sl_b / (nprimes + 1)
            if w < SQ1b[0]:
                SQ1b[0], SQ1b[1] = w, p
            if p <= X1:
                if sl_ < SL2[0]:
                    SL2[0], SL2[1] = sl_, p
                w2 = sl_ / nprimes
                if w2 < SQ2[0]:
                    SQ2[0], SQ2[1] = w2, p
                if sl_b < SL2b[0]:
                    SL2b[0], SL2b[1] = sl_b, p
                w2b = sl_b / (nprimes + 1)
                if w2b < SQ2b[0]:
                    SQ2b[0], SQ2b[1] = w2b, p
                if g > G2[0]:
                    G2[0], G2[1] = g, p
            # ---- per-decade profile and histogram (informational) ----
            while p >= THR[di]:
                di += 1
            decNP[di] += 1
            d = decB[di]
            if bP > d[0]:
                d[0], d[1] = bP, p
            d = decA[di]
            if aT > d[0]:
                d[0], d[1] = aT, p
            if aT > 0.0:
                n_th_gt += 1                 # theta(p) > p
            k = int((bP - HB0) / HBW)
            if k < 0:
                k = 0
            elif k > NB:
                k = NB
            histB[k + 1] += 1
            if p <= X1:
                if bP > B2[0]:
                    B2[0], B2[1] = bP, p
                if bP > C_T:
                    v2[0] += 1
                if cP > C2[0]:
                    C2[0], C2[1] = cP, p - 1
                if cP > C_T:
                    v2[2] += 1
                if aT > A2[0]:
                    A2[0], A2[1] = aT, p
                if aT > C_T:
                    v2[1] += 1
            if p >= X1:
                psi_profile(di, p, *psi_point(p, l, Tb, S + Sc), (S + Sc) / s)   # (psi - theta)(p) = S
        else:
            t = T + l; c += (T - t) + l; T = t
        pprev = p
        pending.append(l)
        npend += 1
        nprimes += 1
        if npend >= BLOCK:
            blocks.append(math.fsum(pending))
            pending = array("d")
            npend = 0
        p = sv.find(1, p + 1)
    theta_N = T + c
    psi_N = theta_N + S + Sc
    theta_exact_N = math.fsum(blocks + [math.fsum(pending)])
    psi_exact_N = theta_exact_N + math.fsum(hl)
    pi_N = nprimes
    t_main = time.time() - t0

    # endpoint candidates (X0, X1, N are not prime powers, so the step functions do not jump there)
    def dec_idx(x):
        return sum(1 for t in THR if x >= t)

    def theta_point(X, th, full, t2):
        sq = sqrt(X)
        f = (X - th) / sq                      # x - theta(x) >= 0 direction
        e = (th - X) / sq                      # theta(x) - x direction
        if full:
            if f > B1[0]:
                B1[0], B1[1] = f, ("端点", X)
            if f > C_T:
                v1[0] += 1
            if f > C1[0]:
                C1[0], C1[1] = f, X
            if f > C_T:
                v1[2] += 1
            if e > A1[0]:
                A1[0], A1[1] = e, ("端点", X)
            if e > C_T:
                v1[1] += 1
        if t2:
            if f > B2[0]:
                B2[0], B2[1] = f, ("端点", X)
            if f > C_T:
                v2[0] += 1
            if f > C2[0]:
                C2[0], C2[1] = f, X
            if f > C_T:
                v2[2] += 1
            if e > A2[0]:
                A2[0], A2[1] = e, ("端点", X)
            if e > C_T:
                v2[1] += 1

    table[N] = dict(theta=theta_exact_N, psi=psi_exact_N, theta_run=theta_N, pi=pi_N,
                    S=math.fsum(hl))
    theta_point(X0, table[X0]["theta"], True, True)
    if has_t1:
        theta_point(X1, table[X1]["theta"], True, True)
    theta_point(N, table[N]["theta"], True, False)
    if has_t1:
        for X in (X1, N):                      # psi endpoints
            th, ps = table[X]["theta"], table[X]["psi"]
            sq = sqrt(X)
            f = (X - ps) / sq
            e = (ps - X) / sq
            if f > PB[0]:
                PB[0], PB[1] = f, ("端点", X)
            if f > C_P:
                v3[0] += 1
            if f > PC[0]:
                PC[0], PC[1] = f, X
            if f > C_P:
                v3[2] += 1
            if e > PA[0]:
                PA[0], PA[1] = e, ("端点", X)
            if e > C_P:
                v3[1] += 1
            idx = dec_idx(X) if X != N else max(dec_idx(N) - 1, 0)     # x = N closes the last full decade
            if e > decPA[idx][0]:
                decPA[idx][0], decPA[idx][1] = e, X
            if f > decPB[idx][0]:
                decPB[idx][0], decPB[idx][1] = f, X
            psi_checks(X, ps - th)

    # ================================================================ literal scan of every integer
    t0 = time.time()
    hlogs = [hl[i] for i in range(nh) if X0 <= hq[i] <= scan_limit]
    R, cnt = literal_scan(sv, X0, scan_limit, table[X0]["theta"], table[X0]["S"], hlogs)
    t_scan = time.time() - t0

    ok1 = v1[0] + v1[1] + v1[2] == 0
    ok2 = v2[0] + v2[1] + v2[2] == 0 and (scan_limit < X1 or cnt["t2_xmT"] + cnt["t2_Tmx"] == 0)
    ok3 = v3[0] + v3[1] + v3[2] == 0
    ok4a, ok4b = v4[0] == 0, v4[1] == 0
    m1 = max(B1[0], A1[0]); m2 = max(B2[0], A2[0]); m3 = max(PB[0], PA[0])

    # ================================================================ report
    P("# θ、ψ 偏差的数值剖面（埃氏筛到 %d）" % N)
    P()
    P("生成时间 %s，Python %s，脚本 `scripts/compute/theta_psi_profile.py`，参数 `LIMIT = %d, scan-limit = %d`。" % (
        time.strftime("%Y-%m-%d %H:%M:%S"), sys.version.split()[0], N, scan_limit))
    P()
    P("θ(x) = Σ_{p≤x} log p，ψ(x) = Σ_{p^k≤x} log p = Σ_{n≤x} Λ(n)（与 Mathlib 的 `Chebyshev.theta` / `Chebyshev.psi` 一致）。")
    P("θ、ψ 是阶梯函数，在相邻跳跃点之间为常数 c；此时 (x−c)/√x 严格递增、(c−x)/√x 严格递减，")
    P("故 (x−θ)/√x 的上确界出现在「下一个跳跃点之前」(x→q⁻)，(θ−x)/√x 的最大值出现在「跳跃点之上」(x=q)。")
    P("下面在每个跳跃点的两个位置逐一检查，并补上区间端点，这覆盖了区间内**所有实数** x；")
    P("整数格点另行逐一扫描 [30000, %d] 作为独立交叉验证。" % scan_limit)
    P()
    P("## 0. 结论速览")
    P()
    P("| 项 | 命题 | 区间 | 结论 | 关键数值 | 余量 |")
    P("|---|---|---|---|---|---|")
    row(["1", "目标：|θ(x) − x| ≤ 3.9252·√x", "[30000, %d]" % N, verdict(v1[0] + v1[1] + v1[2]),
         "max |θ−x|/√x = %s" % fmt(m1), margin(m1, C_T)])
    row(["2", "T2：|θ(x) − x| ≤ 3.9252·√x", "[30000, 10⁶]", verdict(0 if ok2 else 1),
         "max |θ−x|/√x = %s" % fmt(m2), margin(m2, C_T)])
    if has_t1:
        row(["3", "T1：|ψ(x) − x| ≤ 0.94·√x", "[10⁶, %d]" % N, verdict(v3[0] + v3[1] + v3[2]),
             "max |ψ−x|/√x = %s" % fmt(m3), margin(m3, C_P)])
        row(["4a", "ψ − θ ≤ log 4·(√x + x^⅓ + x^⅕ + x^⅐)", "[10⁶, %d]" % N, verdict(v4[0]),
             "最小余量 = %s" % fmt(L4.v), "见第 4 节"])
        row(["4b", "ψ − θ ≤ 1.56·√x", "[10⁶, %d]" % N, verdict(v4[1]),
             "max (ψ−θ)/√x = %s" % fmt(PT.v), margin(PT.v, C_PT)])
    P()
    P("- 计算规模：π(N) = %d；素数幂 p^k（k ≥ 2）共 %d 个（平方 %d 个，最大指数 %d）；筛法 %.1f s，主扫描 %.1f s，整数逐点扫描 %.1f s，总 %.1f s。" % (
        pi_N, nh, n_sq, max(t[1] for t in hpp), t_sieve, t_main, t_scan, time.time() - t_start))
    P()

    # ---------------------------------------------------------------- 1
    P("## 1. 目标命题：|θ(x) − x| ≤ 3.9252·√x 于 [30000, %d]（全部实数）" % N)
    P()
    P("| 量 | 检查点 | 最大值 | 位置 | 界 | 余量 | 违例点数 | 结论 |")
    P("|---|---|---|---|---|---|---|---|")
    row(["max (x − θ(x))/√x", "素数之前 x→p⁻", fmt(B1[0]), where(B1[1], "before"), fmt(C_T), margin(B1[0], C_T), str(v1[0]), verdict(v1[0])])
    row(["max (θ(x) − x)/√x", "素数之上 x = p", fmt(A1[0]), where(A1[1]), fmt(C_T), margin(A1[0], C_T), str(v1[1]), verdict(v1[1])])
    row(["max (x − θ(x))/√x", "整数格点 x = p − 1", fmt(C1[0]), where(C1[1]), fmt(C_T), margin(C1[0], C_T), str(v1[2]), verdict(v1[2])])
    P()
    P("**结论 1：%s。** 两方向合起来 max |θ(x) − x|/√x = %s，对 3.9252 的余量为 %s。" % (
        verdict(v1[0] + v1[1] + v1[2]), fmt(m1), fmt(C_T - m1)))
    P()
    P("- 绝对余量：min [3.9252·√x − (x − θ(x))] = %s（x → %d⁻）；min [3.9252·√x − (θ(x) − x)] = %s（x = %d）。" % (
        fmt(SL1[0]), SL1[1], fmt(SL1b[0]), SL1b[1]))
    P("- 范围内最大素数间隔：%d（素数 %d 与下一个素数之间）。" % (G1[0], G1[1]))
    P()
    # ---------------------------------------------------------------- 2
    P("## 2. 前提 T2：|θ(x) − x| ≤ 3.9252·√x 于 [30000, 10⁶]")
    P()
    P("| 方式 | 量 | 检查点 | 最大值 | 位置 | 余量 | 违例点数 | 结论 |")
    P("|---|---|---|---|---|---|---|---|")
    row(["跳跃点（覆盖全部实数）", "max (x − θ(x))/√x", "x→p⁻", fmt(B2[0]), where(B2[1], "before"), margin(B2[0], C_T), str(v2[0]), verdict(v2[0])])
    row(["跳跃点（覆盖全部实数）", "max (θ(x) − x)/√x", "x = p", fmt(A2[0]), where(A2[1]), margin(A2[0], C_T), str(v2[1]), verdict(v2[1])])
    row(["跳跃点（整数格点）", "max (x − θ(x))/√x", "x = p − 1", fmt(C2[0]), where(C2[1]), margin(C2[0], C_T), str(v2[2]), verdict(v2[2])])
    if scan_limit >= X1:
        for name, lab in (("t2_xmT", "max (x − θ(x))/√x"), ("t2_Tmx", "max (θ(x) − x)/√x")):
            v, x = R[name]
            row(["整数逐点扫描", lab, "每个整数", fmt(v), "x = %d" % x, margin(v, C_T), str(cnt[name]), verdict(cnt[name])])
        agree = (abs(R["t2_xmT"][0] - C2[0]) < 1e-12 and R["t2_xmT"][1] == C2[1]
                 and abs(R["t2_Tmx"][0] - A2[0]) < 1e-12 and R["t2_Tmx"][1] == A2[1])
        P()
        P("**结论 2：%s。** 10⁶ 以内共 %d 个整数逐一检查，违例 %d 个；逐点扫描与跳跃点法给出的最大值和位置%s。" % (
            verdict(0 if ok2 else 1), X1 - X0 + 1, cnt["t2_xmT"] + cnt["t2_Tmx"], "一致" if agree else "**不一致**"))
    else:
        P()
        P("**结论 2（跳跃点法）：%s。** 整数逐点扫描上限 %d < 10⁶，未覆盖整个 T2 区间。" % (
            verdict(0 if ok2 else 1), scan_limit))
    P()
    P("- T2 的绝对余量：min [3.9252·√x − (x − θ(x))] = %s（x → %d⁻；此处 θ(x) 只用到 ≤ %d 的 %d 个素数）；" % (
        fmt(SL2[0]), SL2[1], SL2[1] - 1, sv[2:SL2[1]].count(1)))
    P("  min [3.9252·√x − (θ(x) − x)] = %s（x = %d）；范围内最大素数间隔 %d（素数 %d 之后）。" % (
        fmt(SL2b[0]), SL2b[1], G2[0], G2[1]))
    P("- 换算成「每个 log p 允许的误差」：min [余量 / 该点 θ 中素数的个数] = %s（x → %d⁻）与 %s（x = %d）。" % (
        fmt(SQ2[0]), SQ2[1], fmt(SQ2b[0]), SQ2b[1]))
    P("  即：若形式化计算时每个 log p（p ≤ 10⁶）的近似误差都小于 %s，则 T2 的不等式在整个区间上仍然成立。" % fmt(min(SQ2[0], SQ2b[0])))
    P()

    if has_t1:
        # ------------------------------------------------------------ 3
        P("## 3. 前提 T1：|ψ(x) − x| ≤ 0.94·√x 于 [10⁶, %d]（全部实数；跳跃点 = 素数与素数幂）" % N)
        P()
        P("| 量 | 检查点 | 最大值 | 位置 | 界 | 余量 | 违例点数 | 结论 |")
        P("|---|---|---|---|---|---|---|---|")
        row(["max (x − ψ(x))/√x", "跳跃点之前 x→q⁻", fmt(PB[0]), where(PB[1], "before"), fmt(C_P), margin(PB[0], C_P), str(v3[0]), verdict(v3[0])])
        row(["max (ψ(x) − x)/√x", "跳跃点之上 x = q", fmt(PA[0]), where(PA[1]), fmt(C_P), margin(PA[0], C_P), str(v3[1]), verdict(v3[1])])
        row(["max (x − ψ(x))/√x", "整数格点 x = q − 1", fmt(PC[0]), where(PC[1]), fmt(C_P), margin(PC[0], C_P), str(v3[2]), verdict(v3[2])])
        P()
        P("**结论 3：%s。** max |ψ(x) − x|/√x = %s，对 0.94 的余量为 %s。" % (
            verdict(v3[0] + v3[1] + v3[2]), fmt(m3), fmt(C_P - m3)))
        P()

        # ------------------------------------------------------------ 4
        P("## 4. 归约中的中间不等式，于 [10⁶, %d]" % N)
        P()
        P("ψ − θ 在相邻素数幂之间为常数，而各式右端都递增，故只需在每个素数幂 p^k（k ≥ 2）处及 x = 10⁶ 检查。")
        P()
        P("| 不等式 | 关键数值 | 位置 | 余量 | 违例点数 | 结论 |")
        P("|---|---|---|---|---|---|")
        row(["ψ − θ ≤ log 4·(√x + x^⅓ + x^⅕ + x^⅐)", "最小余量 %s" % fmt(L4.v), where(L4.x), "见左", str(v4[0]), verdict(v4[0])])
        row(["ψ − θ ≤ 1.56·√x", "max (ψ−θ)/√x = %s" % fmt(PT.v), where(PT.x), margin(PT.v, C_PT), str(v4[1]), verdict(v4[1])])
        row(["（附加）ψ − θ ≤ ψ(√x) + ψ(x^⅓) + ψ(x^⅕)，Mathlib `psi_sub_theta_le_psi_add_psi_add_psi`",
             "最小余量 %s" % fmt(CPm.v), where(CPm.x), "见左", str(v4[2]), verdict(v4[2])])
        row(["（附加）ψ − θ ≤ Σ_{k∈{2,3,5}} [log 4·x^(1/k) + 2·x^(1/2k)·log x / k]，由 `Chebyshev.psi_le` 推出",
             "max 比值 = %s" % fmt(PLr.v), where(PLr.x), "最小余量 %s" % fmt(PLs.v), str(v4[3]), verdict(v4[3])])
        P()
        P("**结论 4：** (a) ψ − θ ≤ log 4·(√x + x^⅓ + x^⅕ + x^⅐)：%s，最小余量 %s（x = %s）；" % (
            verdict(v4[0]), fmt(L4.v), L4.x))
        P("(b) ψ − θ ≤ 1.56·√x：%s，max (ψ−θ)/√x = %s（x = %s），余量 %s。" % (
            verdict(v4[1]), fmt(PT.v), PT.x, fmt(C_PT - PT.v)))
        P()
        P("常数链（供 Lean 归约参考，各步右端均递减，最大值在 x = 10⁶）：")
        P()
        P("| 用来界 ψ(t) 的引理 | 得到的 ψ−θ ≤ B(x) | B(x)/√x 在 x=10⁶ | 在 x=10¹⁰ | 0.94 + B/√x 在 10⁶ | ≤ 3.9252？ |")
        P("|---|---|---|---|---|---|")
        cp_fac = lambda x: x ** 0.5 + x ** (1.0 / 3) + x ** 0.2                      # Costa-Pereira 三项
        doc_fac = lambda x: x ** 0.5 + x ** (1.0 / 3) + x ** 0.2 + x ** (1.0 / 7)     # 目标文档的四项
        c46 = LOG4 + 4.0
        chains = [
            ("`theta_le_log4_mul_x`（θ t ≤ log 4·t，只对 θ）配四项", lambda x: LOG4 * doc_fac(x)),
            ("`psi_le_const_mul_self`（ψ t ≤ (log 4+4)·t）配 Costa–Pereira 三项", lambda x: c46 * cp_fac(x)),
            ("`psi_le_const_mul_self`（ψ t ≤ (log 4+4)·t）配四项", lambda x: c46 * doc_fac(x)),
            ("`psi_le`（ψ t ≤ log 4·t + 2√t·log t）配 Costa–Pereira 三项", psi_le_chain),
        ]
        for name, fn in chains:
            b6, b10 = fn(10**6) / 10**3, fn(10**10) / 10**5
            row([name, "—", "%.6f" % b6, "%.6f" % b10, "%.6f" % (C_P + b6), "是" if C_P + b6 <= C_T else "**否**"])
        P()
        P()

    # ---------------------------------------------------------------- 5
    P("## 5. 数据表（θ、ψ 为 fsum 精确重算值；差值 = 函数值 − x）")
    P()
    P("| x | π(x) | θ(x) | ψ(x) | θ(x) − x | ψ(x) − x | (x − θ(x))/√x | (x − ψ(x))/√x | ψ(x) − θ(x) |")
    P("|---|---|---|---|---|---|---|---|---|")
    pw = {10**k: k for k in range(3, 11)}
    for X in sorted(table):
        d = table[X]
        lab = "10^%d" % pw[X] if X in pw else "%d" % X
        row([lab, "%d" % d["pi"], "%.6f" % d["theta"], "%.6f" % d["psi"], "%.6f" % (d["theta"] - X),
             "%.6f" % (d["psi"] - X), fmt((X - d["theta"]) / sqrt(X)), fmt((X - d["psi"]) / sqrt(X)),
             "%.6f" % d["S"]])
    P()

    # ---------------------------------------------------------------- 6 distribution
    P("## 6. 分布：逐十进段的极值与直方图（信息性）")
    P()
    P("θ 的量在素数处取（x→p⁻ 与 x = p），ψ 的量在跳跃点 q 处取（q ≥ 10⁶）；x = 10⁶ 与 x = N 两个端点并入所在段。")
    P()
    P("| 区间 | 素数个数 | max (x−θ)/√x | 位置 | max (θ−x)/√x | 位置 | 跳跃点个数 | max (x−ψ)/√x | 位置 | max (ψ−x)/√x | 位置 | max (ψ−θ)/√x | 位置 |")
    P("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    for i in range(nd):
        if decNP[i] == 0 and decNQ[i] == 0 and decPA[i][1] == 0:
            continue
        lab = "[30000, 10⁵)" if i == 0 else "[10^%d, 10^%d)" % (4 + i, 5 + i)
        if decNQ[i] or decPA[i][1]:
            cells = [str(decNQ[i]), fmt(decPB[i][0]), where(decPB[i][1], "before"), fmt(decPA[i][0]),
                     where(decPA[i][1]), fmt(decPT[i][0]), where(decPT[i][1])]
        else:
            cells = ["—"] * 6
        row([lab, str(decNP[i]), fmt(decB[i][0]), where(decB[i][1], "before"), fmt(decA[i][0]),
             where(decA[i][1])] + cells)
    P()
    P("- 范围内满足 θ(p) > p 的素数个数：%d。" % n_th_gt)
    P()
    P("直方图（θ：每个素数 p ≥ 30000 处的 (p − θ(p⁻))/√p；ψ：每个跳跃点 q ≥ 10⁶ 处的 (ψ(q) − q)/√q）：")
    P()
    P("| θ 比值区间 | 素数个数 | 占比 | ψ 比值区间 | 跳跃点个数 | 占比 |")
    P("|---|---|---|---|---|---|")
    labB = ["< 0"] + ["[%.2f, %.2f)" % (HB0 + i * HBW, HB0 + (i + 1) * HBW) for i in range(NB)] + ["≥ %.0f" % (HB0 + NB * HBW)]
    labP = ["< %g" % HP0] + ["[%+.3f, %+.3f)" % (HP0 + i * HPW, HP0 + (i + 1) * HPW) for i in range(NPB)] + ["≥ %g" % (HP0 + NPB * HPW)]
    totB, totP = sum(histB), sum(histP)
    for i in range(max(len(labB), len(labP))):
        c1 = [labB[i], str(histB[i]), "%.3f%%" % (100.0 * histB[i] / totB) if totB else "—"] if i < len(labB) else ["", "", ""]
        c2 = [labP[i], str(histP[i]), "%.3f%%" % (100.0 * histP[i] / totP) if totP else "—"] if i < len(labP) else ["", "", ""]
        row(c1 + c2)
    P()
    P("- 直方图总数：θ %d（应等于范围内素数个数 %d）；ψ %d。" % (totB, sum(decNP), totP))
    P()
    P("记录值序列（比值创新高的跳跃点；θ 看 x→p⁻ 处的 (p − θ(p⁻))/√p，ψ 看 x = q 处的 (ψ(q) − q)/√q 与 x→q⁻ 处的 (q − ψ(q⁻))/√q）：")
    P()
    P("| θ：p | (p − θ(p⁻))/√p | ψ：q | (ψ(q) − q)/√q | ψ：q | (q − ψ(q⁻))/√q |")
    P("|---|---|---|---|---|---|")
    def short(rec, keep=15):
        """(q, value, omitted) list; long record lists are cut to the first and last `keep` entries."""
        if len(rec) <= 2 * keep + 2:
            return [(q, v, False) for q, v in rec]
        return [(q, v, False) for q, v in rec[:keep]] + [(len(rec) - 2 * keep, 0.0, True)] + \
            [(q, v, False) for q, v in rec[-keep:]]

    lists = (short(recB), short(recPA), short(recPB))
    for i in range(max(len(l) for l in lists)):
        c = []
        for l in lists:
            if i >= len(l):
                c += ["", ""]
            elif l[i][2]:
                c += ["…（省略 %d 项）" % l[i][0], ""]
            else:
                c += [str(l[i][0]), fmt(l[i][1])]
        row(c)
    P()

    # ---------------------------------------------------------------- 7 cross checks
    P("## 7. 交叉核对")
    P()
    P("- θ(N)：Neumaier 累加值 %s，fsum 值 %.6f，相差 %.2e。" % (fmt(theta_N), theta_exact_N, theta_N - theta_exact_N))
    for X in sorted(table):
        d = table[X]
        K = int(math.log(X) / math.log(2))
        ident = d["theta"] + math.fsum(th_arr[iroot(X, k)] for k in range(2, K + 1))   # psi = sum_{k>=1} theta(x^(1/k))
        P("- x = %d：ψ 的两种算法（在素数幂处逐个加上 log p；恒等式 Σ_{k≥1} θ(x^(1/k))）之差 %.2e；θ 的 Neumaier 值与 fsum 值之差 %.2e。" % (
            X, ident - d["psi"], d["theta_run"] - d["theta"]))
    P("- 整数逐点扫描 [30000, %d] 与跳跃点法的对照（整数格点上的最大值本应相等；若跳跃点法的最大值位置超出扫描范围则只应有 ≤ 关系）：" % scan_limit)

    def cmp(name, main, lab):
        v, x = R[name]
        if isinstance(main[1], tuple):
            inside = main[1][1] <= scan_limit
        else:
            inside = main[1] <= scan_limit
        if inside:
            tag = "一致" if abs(v - main[0]) < 1e-9 else "**不一致**"
        else:
            tag = "跳跃点法的最大值在扫描范围之外（x = %s），逐点值 ≤ 跳跃点值：%s" % (
                main[1], "是" if v <= main[0] + 1e-9 else "**否**")
        P("  - %s：逐点扫描 %s（x = %d）；跳跃点法 %s；%s" % (lab, fmt(v), x, fmt(main[0]), tag))

    cmp("th_xmT", C1, "max (x − θ(x))/√x")
    cmp("th_Tmx", A1, "max (θ(x) − x)/√x")
    cmp("t2_xmT", C2, "max (x − θ(x))/√x，T2 区间")
    cmp("t2_Tmx", A2, "max (θ(x) − x)/√x，T2 区间")
    if scan_limit >= X1 and has_t1:
        cmp("psi_xmP", PC, "max (x − ψ(x))/√x")
        cmp("psi_Pmx", PA, "max (ψ(x) − x)/√x")
        cmp("pt", [PT.v, PT.x], "max (ψ(x) − θ(x))/√x")
    P("  - 违例计数（整数格点）：目标命题 %d + %d，T2 %d + %d，T1 %d + %d，ψ − θ ≤ 1.56√x 共 %d。" % (
        cnt["th_xmT"], cnt["th_Tmx"], cnt["t2_xmT"], cnt["t2_Tmx"], cnt["psi_xmP"], cnt["psi_Pmx"], cnt["pt"]))
    P()
    P("- 累加误差控制：主扫描用 Neumaier 补偿求和，数据表用 `math.fsum`（分块、每块精确舍入）重算；")
    P("  整数逐点扫描同样用 Neumaier 求和。双精度在 10⁹ 处的 ulp ≈ 1.2e-7，远小于任何余量。")


if __name__ == "__main__":
    main()
