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

## Corrected comparison at five targets

Since all candidate primes are odd, draw only from the `H/4` odd integers
in the window. For each target, multiply the observed hit fraction by
`H/4`. Using the integer count `H/2` as in the earlier version inflated
the estimates by roughly two. Direct uniform sampling from the odd
progression also avoids rounding the even right endpoint back to the
preceding odd integer.

The table uses one million samples with replacement per target and seed
20261219. The third column gives the pair estimate in units of 10^14.
Column four uses the continuous major-arc model in
`scripts/compute/major_model_probe.py` evaluated at the same targets.
Column five equals 1737.08 times the estimated pair count divided by H,
minus column four. A value above −0.25 would suffice if the pair count
were a rigorous lower bound and the model a rigorous upper bound.

| n | hits | estimated pairs / 10^14 | model / H | estimated margin relative to model |
|---|---:|---:|---:|---:|
| L | 1640 | 4.1000 | 0.722237 | −0.010034 |
| L+2 | 3552 | 8.8800 | 1.593438 | −0.050911 |
| (L+C)/2 | 1437 | 3.5925 | 0.658915 | −0.034869 |
| C−2 | 1506 | 3.7650 | 0.659210 | −0.005199 |
| C | 2017 | 5.0425 | 0.882151 | −0.006228 |

All numerical estimates in this table are heuristic. In particular,
L+2 and C exceed 0.725 in the continuous model. This suggests allowing
the major-arc budget to vary with n. The calculation says nothing
conclusive about the true major-arc coefficient.

## Lean proof for the five targets

[WindowPairWitnesses.lean](../../lean/scratch/mixed-circle/WindowPairWitnesses.lean)
verifies four distinct pairs for each target in the table. It uses
`Mathlib.Tactic.Primality` to verify Lucas certificates for every summand.
For example, at L the smallest first prime used here is
500000000000000831 with complement 3246994889972251841. Neither the
random sample nor a Python primality result enters the proof. A subset
of `pairs n` with four elements gives the count, and `count_bounds`
gives `6948.32 ≤ mass n`. Both the count and mass statements depend
only on `propext`, `Classical.choice`, and `Quot.sound`.

The lower bound remains far below the counting bridge. Explicit witnesses
cost at least one witness per counted pair in this construction. Even for
one target, 143920000000000 first primes stored in eight bytes each
would occupy over 1.15 petabytes before any certificates. This estimate
applies to explicit uncompressed lists only.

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

The samples suggest a numerical scale. The verified
conditional bridge still needs a genuinely binary input (a
pointwise Goldbach theorem in the exact windows or an equivalent
minor-arc estimate).  No theorem among the examined modules supplied that input.

## Reproduction

```powershell
& 'C:\Users\w1857\miniconda3\envs\goldbach\python.exe' `
 scripts/compute/window_pair_probe.py --samples 1000000 --seed 20261219 --compare-major
& 'C:\Users\w1857\miniconda3\envs\goldbach\python.exe' scripts/compute/window_pair_witnesses.py
$env:LEAN_PATH = (Get-Content logs/mixed-circle/lean-path.txt) + ';' + (Resolve-Path lean/scratch/mixed-circle).Path
& 'tools\toolchains\lean-4.36.0-windows\bin\lean.exe' -j2 lean/scratch/mixed-circle/WindowPairWitnesses.lean
```
