# Adaptive cutoff and fixed-arc inclusion certificate

The file `AdaptiveArcInclusion.lean` defines the adaptive set used in the
finite-major cutoff interface,

\[
\mathcal A_n=\{t: \exists q,a, q\le Q(n),
 |t-a/q|\le Q(n)/(qn)\},\qquad Q(n)=(\log_2(n+2))^2.
\]

It proves, for every `L ≤ n ≤ C`,

```lean
arcs 105 ⊆ adaptiveArcs n
```

The proof is fully numerical.  Since `Q(n) ≥ 3721`, `n ≤ 4H`, and
`105·n ≤ 420H < 3721H ≤ Q(n)H`, each fixed-arc radius
`105/(dH)` is at most the adaptive radius `Q(n)/(dn)`.  Denominator and
coprimality conditions are preserved.

It also proves that `1/1051 ∈ adaptiveArcs n` whenever `L ≤ n`, because
`1051 ≤ Q(n)`.  Together with the existing certificate that
`1/1051 ∉ arcs 1050`, this gives a strict denominator-cutoff mismatch for
the corresponding set definitions.  The result concerns arc geometry only.
It does not convert prefix von Mangoldt estimates into the finite-window
coefficient in the target.

The same file proves the reverse inclusion fails at the endpoint.  The point
`t = 1/10^15` lies in `arcs 1050`, while it is outside `adaptiveArcs C`.
For every denominator `q ≤ Q(C)=3721`, the determinant lower bound gives

a distance at least `1/(10^15 q)`, whereas the adaptive radius is
`3721/(q C)`.  Since `3721·10^15 < C=4·10^18`, the latter is strictly
smaller.  Thus the two arc families are genuinely incomparable at the
`1050` level, even though the fixed `105` arcs are contained in the adaptive
family.
