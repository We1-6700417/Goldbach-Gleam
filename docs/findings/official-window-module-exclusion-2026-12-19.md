# Audit of existing Goldbach modules for the prescribed windows

The current repository snapshot was searched for a theorem that could supply
the missing pointwise lower bound for

```text
p ∈ (H/2,H],   n-p ∈ [L-H,C-H/2-1].
```

No such theorem was found.

`BalancedGoldbachPositiveProportion` gives a positive proportion of targets
with both primes in `[n/3,2n/3]`.  `CentralGoldbachGlobal` gives an exceptional
set estimate for the same central condition.  In the present range,
`n/3 ≥ 1.248...·10^18`, so this central interval does not intersect the first
window `(5·10^17,10^18]`.  These modules therefore cannot imply the required
window statement, even after specializing their parameters.

`ArcBudgetTransfer` proves an abstract implication from a positive major-arc
budget and a negative minor-arc budget to existence of an unrestricted prime
pair.  It does not prove either budget estimate and has no prescribed-window
restriction.  `ArcCoefficientSum` is only the full-circle Fourier identity.

The official target has no allowed project imports, so these snapshot modules
cannot be imported into the target file in any case.  The exact-window input
remains a genuinely binary, pointwise theorem absent from the current module
catalogue.
