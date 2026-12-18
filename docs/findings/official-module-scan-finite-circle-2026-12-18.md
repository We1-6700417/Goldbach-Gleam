# Official Lean module scan for finite-circle mixed-prime target

## Frozen task
Target file `prep-repo/lean/Conjectures/Goldbach/FiniteCircleMixedPrimeSignedComplement.lean` is a `sorry` template. Current `prepare-task` metadata has `imports=[]`, so no cross-module imports are permitted in the target proof. 

## Relevant verified modules and conclusions

- `Conjectures.Goldbach.MixedCoefficient` (`lean/gp/lean/Conjectures/Goldbach/MixedCoefficient.lean`) proves exact full-circle Fourier orthogonality for finite exponential sums, reducing a product coefficient to additive convolution.
- `Conjectures.Goldbach.ArcCoefficientSum` and `Conjectures.Goldbach.ArcBudgetTransfer` prove full-circle major+minor indicator splitting and abstract budget inequalities. They do not estimate the actual mixed prime windows.
- `Conjectures.Goldbach.ArcMajorFloor` proves an asymptotic major-arc lower bound: `∃ c N, 0<c ∧ ∀ n≥N, Even n → c*n ≤ major n`. The cutoff and `N` are existential and the model is a single prime sum over `[1,n]`, not windows `I=(H/2,H]`, `J=[L-H,C-H/2-1]`.
- `Conjectures.Goldbach.FiniteMajorFixedModelBounds` proves for `n≥4*10^18`, `30 ∣ n` a lower bound for a von Mangoldt model with denominators `q≤105`, namely `(7/2)n < C n`, and model energy `<6n`. It is not a true-prime estimate, has divisibility restriction, and uses `[1,n]` sums.
- `Conjectures.Goldbach.FiniteMajorForwardMargin` gives a forward transfer inequality from model to actual von Mangoldt sum, conditional on an assumed energy `U≤n/10`; it still uses `q≤105`, `[1,n]`, and does not concern mixed windows.
- `Conjectures.Goldbach.FiniteMajorBmorConditionalEnergy` gives an energy bound under an explicit AP discrepancy premise for `q≤105`, and `Conjectures.Goldbach.FixedApThetaHalfBudget` provides a finite AP bound for `10^16≤n<exp(exp(19/5))`, q≤105. These can support a standard major-arc argument, but neither module is importable under current `imports=[]`, and neither addresses mixed windows directly.
- `Conjectures.Goldbach.FiniteMajorPhaseBmorThreeRanges` and `FinitePhase*` are further q≤105 von Mangoldt AP estimates requiring an explicit AP bound. No pair-count lower bound appears.
- `Conjectures.Goldbach.GrhWindowsShort`, `GrhWindowsWindow`, `GrhWindowsUniformTest`, `GrhWindowsCenteredPrime`, `GrhWindowsDyadic`, `GrhWindowsThirds`, `GrhWindowsClassEnergy` provide conditional GRH progression estimates, asymptotic or existential. They do not give a pointwise mixed-window pair lower bound for every target `n∈[L,C]`.
- `Conjectures.Goldbach.UnconditionalMinorFiveSixths` supplies an eventual minor-arc sup bound for a single `[1,n]` prime sum with existential threshold `N`; no explicit finite threshold and no mixed-window estimate.
- `Conjectures.Goldbach.PairErrorsLinfty`, `PairErrorsL2`, `PairErrorsCross`, `PairErrorsMinorMargin`, `PairErrorsMassProduct`, etc. are abstract convolution inequalities only. They require externally supplied pointwise error bounds and contain no prime-window estimate.
- `Conjectures.Goldbach.Endgame` is an abstract asymptotic assembly theorem; it has existential thresholds and single-window decomposition, so cannot instantiate the finite target.
- `Conjectures.Goldbach.FinitePostBoundaryPrimeBlock`, `FinitePostBoundaryThrough32768`, `FinitePostBoundaryThrough524288` cover tiny terminal ranges immediately above `4*10^18`, not all `[13*2^58,4*10^18]` and not the stated mixed windows.

## Search result
No module or theorem in the verified `Conjectures.Goldbach` catalog gives either

1. a pointwise lower bound for the true weighted prime-pair mass in the exact windows `I,J` for every even `L≤n≤C`, or
2. a pointwise minor-arc bound for the exact mixed sums strong enough to imply the signed complement inequality.

The unresolved bridge remains the true mixed prime-pair mass/minor-arc estimate. Existing modules are model, asymptotic, conditional, existential-threshold, or single-window results.
