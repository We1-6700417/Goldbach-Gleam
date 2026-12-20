# Two-sided four-factor parity bridge

## 2026-12-20 budget refinement

The exact two-sided Liouville identity can be expanded into a numerical budget.
If `N` is the four-factor candidate count, `P` the prime-prime count, `LP`,
`LQ`, and `LPQ` bound the absolute values of the two one-sided Liouville sums
and their correlation, and `TP`, `TQ` bound the two `cardFactors = 3`
counts, then the identity gives the sufficient inequality

\[
 P \geq \frac{N-L_P-L_Q-L_{PQ}-4T_P-4T_Q}{4}.
\]

This is kernel-checked in `FourFactorBudgetAlgebra.lean`.  With the symmetric
trial budgets

\[
 L_P=L_Q=L_{PQ}=2\cdot 10^{14},\qquad
 T_P=T_Q=10^{13},
\]

the `3 | n` candidate lower bound `N >= 2.5e15` would imply
`P >= 4.55e14`, enough for the `0.73 H` major-arc closure, whose threshold is
`2.77e14`.  The generic candidate lower bound `N >= 1.221e15` gives only
`P >= 1.3525e14` under the same budgets, so it is insufficient.

The result does not provide the Liouville or three-factor bounds.  It gives a
precise target for the remaining parity input and shows that the divisible-by-3
branch has a viable numerical margin while the generic branch needs stronger
or asymmetric estimates.

The four-window sieve proves a pointwise lower bound for positions in the
prescribed windows where both integers have at most four prime factors counted
with multiplicity. This candidate count does not identify prime-prime
positions.

## Exact identity

For every finite set `S` for which both `p` and `n-p` are greater than one and
have at most four prime factors, the verified theorem
`two_sided_four_factor_identity` gives the termwise formula

`1_{p,n-p prime} = (1-lambda(p))(1-lambda(n-p))/4`

` - 1_{Omega(p)=3}(1-lambda(n-p))/2`

` - 1_{Omega(n-p)=3}(1-lambda(p))/2`

` + 1_{Omega(p)=3}1_{Omega(n-p)=3}`.

Here `lambda` is the Liouville function and `Omega` is the prime-factor
count. Summing this identity over `S` is exact. It introduces Liouville and
three-factor correlation terms that are absent from the four-factor count.

## Parity obstruction

The kernel-checked theorem `four_factor_count_does_not_force_prime_pair`
uses `n = 24` and `S = {9}`. Both `9` and `15` have at most four prime
factors, while neither is prime. A positive candidate count with the same
factor-count hypotheses therefore does not imply a prime-prime pair.

For the target, `pointwise_four` supplies at least `1.221e15` candidates, or
`2.5e15` when `3 ∣ n`. To use these numbers in the original theorem one still
needs explicit bounds for the Liouville terms and the two three-factor terms
in the displayed identity. No such pointwise bounds are present in the
allowed modules.

## Verification

The source is
`lean/scratch/mixed-circle/FourFactorParityBridge.lean`.
It compiles with Lean 4.36.0 and its printed theorem dependencies are only
`propext`, `Classical.choice`, and `Quot.sound`.
