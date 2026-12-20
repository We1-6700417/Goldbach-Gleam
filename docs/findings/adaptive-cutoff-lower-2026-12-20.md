# Adaptive major-arc cutoff lower bound

The official adaptive finite-major modules use the arithmetic cutoff
\[
Q(n)=(\operatorname{Nat.log}_2(n+2))^2.
\]
The frozen mixed-circle target has `L = 13·2^58`.  The Lean file
`lean/scratch/mixed-circle/AdaptiveCutoffLower.lean` proves

```lean
adaptiveQ L = 3721
∀ n, L ≤ n → 3721 ≤ adaptiveQ n
```

by monotonicity of `Nat.log`.  Hence every target integer has adaptive
cutoff at least `61^2 = 3721`, while the target's fixed major arc set uses
only denominators up to `105` (and the signed complement uses `1050`).

This is a strict arithmetic mismatch.  It does not by itself prove an arc
set inclusion because the two constructions also use different widths and
the official modules are expressed with prefix von Mangoldt sums.  The
separate certificate `ArcDenominatorGap.lean` gives a concrete point
`1/1051` excluded from `arcs 1050`.

The new theorem compiles under Lean 4.36.0 and uses only the standard
kernel axioms reported by `#print axioms`.
