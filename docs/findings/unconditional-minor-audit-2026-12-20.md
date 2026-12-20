# Audit of the unconditional minor-arc modules

The local modules `Conjectures.Goldbach.MinorBilinearSplit`,
`MinorBilinearSupport`, and `UnconditionalMinorFiveSixths` were inspected for
use in the finite-circle target.

`MinorBilinearSplit` is an algebraic expansion of a minor-arc integral into
low-low, low-high, and high-high pieces.  `MinorBilinearSupport` supplies
absolute-value bounds for the first two pieces.  Its final inequality is a
lower bound for the full integral in terms of the still-uncontrolled
high-high term.  It does not give a signed lower bound for that term.

`UnconditionalMinorFiveSixths` gives a pointwise upper bound for a single prime
exponential sum outside arcs whose denominator cutoff is
`Q(n) = floor(n^(1/3))`.  It has no theorem for the product of the two finite
window sums in the present problem, and no real-part lower bound.  The target
uses the fixed set `arcs 1050`.  The separate certificate
`ArcDenominatorGap.lean` proves that `1/1051` lies outside `arcs 1050` while it
is a centre allowed by the larger-denominator setup, so direct set
substitution is invalid.

Finally, the existing phase-transfer estimate uses
`‖step^q - 1‖ ≤ 2`, yielding an `80 H` variation budget.  The theorem
`phase_transfer_threshold` proves that any uniform phase parameter at least
`161/160` is already too large for transfer using the best current `40 H`
pointwise upper bound.  No available module supplies the missing
q-dependent cancellation.
