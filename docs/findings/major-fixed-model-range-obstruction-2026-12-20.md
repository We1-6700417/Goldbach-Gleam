# Fixed major-model range obstruction

The repository theorem `FiniteMajorFixedModelBounds` has hypotheses

\[
4\cdot 10^{18}\le n,\qquad 30\mid n.
\]

The target interval is \([13\cdot2^{58},4\cdot10^{18}]\).  A new Lean
certificate, `MajorFixedModelRangeObstruction.lean`, proves two facts.

1. Any target-range `n` satisfying \(4\cdot10^{18}\le n\) is exactly the
   endpoint \(C=4\cdot10^{18}\).
2. That endpoint is not divisible by 30, so no target-range integer satisfies
   both hypotheses of `FiniteMajorFixedModelBounds`.

This does not rule out the conditional B-M-O-R energy theorem, which has a
different endpoint hypothesis.  It does show that the fixed finite model
bound cannot supply a pointwise major-arc estimate for any target in this
problem.  A usable route-two proof still needs a theorem with the present
range and without the incompatible `30 ∣ n` condition, together with the
required progression error input.

