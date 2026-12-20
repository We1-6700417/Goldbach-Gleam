# Audit of the finite major-arc modules

The official finite major-arc files contain useful conditional estimates, but
their quantifiers do not provide the pointwise upper bound needed for the
mixed-circle target.

## `FiniteMajorBmorConditionalEnergy`

This theorem assumes an explicit Bombieri--Vinogradov/Montgomery--Odlyzko type
bound for every modulus `3 ≤ q ≤ 105`, every reduced residue class, and every
prefix `m ≥ 8·10^9`.  Under that assumption it proves a quadratic error energy
bound `U n ≤ (3/40)n` for `n ≥ 4·10^18`.

The target interval is `L ≤ n ≤ C` with `C=4·10^18`.  Therefore the lower
condition `4·10^18 ≤ n` can hold in the target interval only at `n=C`.  The
kernel-checked theorem `target_intersection_four_e18` proves this exactly.
The theorem also uses von Mangoldt sums over all integers up to `n`, while the
target coefficient uses the two finite prime windows `I` and `J`.  No theorem
in this module identifies its `U n` with the target's `coeff (M(105),n)`.

## `FiniteMajorFixedModelBounds`

This gives a lower and upper bound for a finite major-arc model, assuming
`n ≥ 4·10^18` and `30 ∣ n`.  No target integer satisfies both assumptions.
Indeed the first assumption forces `n=C`, and the certified theorem
`target_endpoint_not_multiple_thirty` proves `¬30 ∣ C`.

Consequently the fixed-model lower bound cannot be instantiated for any of the
even targets in `[L,C]`.

## `FiniteMajorForwardMargin`

This is a valid conditional assembly theorem.  It requires a model lower bound
`(7/2)n < C n`, a model-energy bound `B n < 6n`, and a true-prime exponential
sum error `U n ≤ n/10`.  The theorem then yields a lower bound for the modeled
full von Mangoldt coefficient.  It does not supply any of these three inputs
for the prescribed finite windows, and it does not convert a von Mangoldt
coefficient into the exact prime-pair mass used by the target.

## `FiniteMajorPhaseBmorThreeRanges` and `FiniteMajorPhaseBmorTailCutoff`

These prove explicit AP exponential-sum bounds under the same external AP
hypothesis and the lower range `n ≥ 4·10^18`.  They concern the full prefix
`[1,n]` and von Mangoldt weights.  They do not provide a finite-window
major-arc coefficient bound for every `L ≤ n ≤ C`.

## Formal asset

`lean/scratch/mixed-circle/FiniteMajorTargetIntersection.lean` contains the
three numerical interface lemmas used above.  It compiles under Lean 4.36.0
with only the standard kernel axioms.
