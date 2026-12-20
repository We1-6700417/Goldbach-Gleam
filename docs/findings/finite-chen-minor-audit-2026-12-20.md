# Finite Chen and minor-bilinear audit

This note records the remaining interfaces after checking the finite Chen,
sieve, and minor-bilinear modules against the mixed-circle target.

## Finite Chen modules

`FiniteChenDistinctFactorBandCap` is an upper bound.  It bounds a weighted
set of prime-plus-two-factor representations by a sum over the intermediate
factor `r`; it does not give a positive lower bound and it does not assert
that the second summand is prime.

`FiniteChenDistinctFactorCubeSplit` and
`FiniteChenUnweightedCountPartition` partition representations involving a
prime, a prime square, or a product of two distinct primes.  They are exact
finite identities, but the mixed and square parts are not binary Goldbach
pairs.  Replacing those parts by a prime indicator would be a parity step.

`FiniteChenDistinctFactorLocalDensity` gives the local residue count for one
prime modulus.  It is compatible with a sieve calculation, but local
positive density does not imply that the surviving integer is prime.  The
kernel-checked counterexample in `WindowSieveCounterexample.lean` gives

\[
 n=24,\quad m=9,\quad n-m=15,\quad n+m=33,
\]

with both endpoints composite while the corresponding local product is
`9/64 > 0`.

## Minor-bilinear module

`MinorBilinearSplit` is an algebraic decomposition into low-low, low-high,
and high-high terms.  It supplies no sign for the high-high term.  The
available unconditional minor estimate controls a single exponential sum on
a different arc set with denominator cutoff `floor(n^(1/3))`.  The target
uses the fixed set `arcs 1050`, and the gap is certified by
`ArcDenominatorGap.lean`.  Consequently the estimate cannot be substituted
for the required signed integral on `unit \ arcs 1050`.

## Consequence for the three-route closure

The verified theorem `ThreeRouteClosure.signed_of_three_route_inputs` now
gives a precise conditional disjunction.  To complete the target one still
needs either

1. a pointwise true-prime pair lower bound in the asymmetric windows, together
   with a major-arc model/error bound, or
2. a phase-sensitive pointwise minor-arc transfer budget.

The checked finite Chen and minor-bilinear inputs provide neither missing
interface.  They remain reusable as exact bookkeeping lemmas, but they do
not close the original theorem.
