# Prescribed-window pair route: numerical probe and obstruction

Date: 2026-12-19

The exact reduction and `PairCountBridge.lean` show that a pointwise
lower bound for

\[
 P(n)=\#\{p\in(H/2,H]: p\text{ and }n-p\text{ are prime}\}
\]

would close the finite-circle target once the corresponding major-arc
upper bound is supplied.  This file records a reproducible scale check
and the reason ordinary progression estimates do not prove this bound.

## Geometry and expected scale

The frozen constants give

```
L = 3746994889972252672
C = 4000000000000000000
```

For every `L <= n <= C`, the allowed p interval is exactly the full
500000000000000000 integers `(H/2,H]`.  The independent-prime heuristic
therefore gives

\[
\int_{H/2}^{H}\frac{dx}{\log x\,\log(n-x)}
  = (2.8514\text{--}2.8569)10^{14}
\]

before the local singular factor.  The bridge threshold is
`143920000000000`, about one half of this baseline.  A singular-factor
correction is expected to increase the count for even `n`.

The script `scripts/compute/window_pair_probe.py` samples p and applies
deterministic 64-bit Miller--Rabin.  With one million samples and seed
20261219 it produced estimates from about `7.28e14` to `1.80e15` for four
endpoint/midpoint targets.  The corrected continuous major-arc model probe
gives normalized model coefficients about `0.66H`--`0.72H` at the same
representative points.  These are heuristic diagnostics only and are not
used as a proof certificate.

## Why GRH/AP information is insufficient

GRH estimates for each progression control the one-variable sums
`sum_{p in I, p = a (mod q)} log p` and the analogous sums for `n-p`.
The desired quantity is their *correlation* at the same p.  Marginal
progression estimates permit the two prime sets to be arranged almost
disjointly, so they do not imply a positive correlation.  This is the
standard parity obstruction for a binary-prime lower-bound sieve.  The
finite local construction in `docs/findings/mixed-sieve.md` gives an
explicit version: it matches all small-modulus progression data within
`2.68e11` while having zero pair mass.

Thus this route has a concrete, checked numerical scale and a verified
conditional bridge, but it still needs a genuinely binary input (a
pointwise Goldbach theorem in the exact windows or an equivalent
minor-arc estimate).  No theorem currently in the allowed Lean imports
provides that input.

## Reproduction

```powershell
& 'C:\Users\w1857\miniconda3\envs\goldbach\python.exe' `
 scripts/compute/window_pair_probe.py --samples 1000000 --seed 20261219
```
