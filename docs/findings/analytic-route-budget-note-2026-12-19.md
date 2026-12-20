# Analytic-route budget note

The strongest unconditional energy bound currently available is

`|coeff(U,n)| <= 37.471 H`.

With the certified per-pair weight lower bound `1737.08`, the signed identity
therefore closes only under the pointwise pair-count hypothesis

`pairs(n) >= 21427337831303107`.

The tighter conditional major-arc budget uses `coeff(M(105),n) < 0.73 H`.
It needs only `pairs(n) >= 277000000000000`; a model bound `<= 0.725 H`
and a pointwise model error `< 0.005 H` imply this upper bound.

The finite-major BMOR modules do not instantiate on the target interval.
`FiniteMajorBmorConditionalEnergy` assumes the target variable `n >= 4e18`,
while `L <= n <= C = 4e18` forces `n = C`.  The fixed-model theorem also
requires `30 ∣ n`, and `30 ∤ C`, so it has no target instance at all.
The BMOR input is a full-prefix von Mangoldt/AP estimate and supplies no
windowed prime-pair lower bound for `I=(H/2,H]` and the corresponding `J`.

The minor-arc route has the independent pointwise obstruction recorded by
`MinorPhaseThreshold`: the available phase-transfer ratio is `rho=2`, while
the energy budget requires `rho < 161/160`.

The published finite Goldbach computation [OliveiraESilvaHerzogPardi2014]
certifies an unrestricted representation through `4e18`; its published table
of minimal representations has largest recorded least prime `9781`, so this
finite result does not certify a representation with the prescribed left
window `I`.

The public research roadmap [GoldbachProofsRoadmap2026] gives the BMOR
fixed-progression premise only for target `n >= 4e18`.  The research-desk page
[GoldbachResearchArcMinorSaving2026] labels the pointwise signed minor-arc
bound as open and explicitly warns that mean-square control is insufficient.
