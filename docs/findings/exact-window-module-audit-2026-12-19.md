# Exact-window module audit (2026-12-19)

## Scope

The prescribed first window is `I=(H/2,H]` with `H=10^18`, and target range starts at `L=13*2^58=3746994889972252672`. For any target `n∈[L,C]`, the exact pair condition is `p∈I`, `Prime p`, `Prime (n-p)`.

## Excluded reusable theorems

* `BalancedGoldbachPositiveProportion.balanced_goldbach_positive_proportion` proves only a positive proportion of targets in `[x,2x]` possess a central pair satisfying `n≤3p≤2n` and the corresponding condition for `q`.
* `CentralGoldbachGlobal.central_goldbach_global_clean` bounds the exceptional cardinality for the same central strip. It is not pointwise and has no prescribed first-window restriction.
* `GrhShortIntervalGoldbachDensity.grh_goldbach_in_short_interval` gives a represented nearby value `m` with `N≤m≤N+2(N^(2/3)+1)`, rather than a representation at `N`; it has no first-summand window restriction.
* `GoldbachGaps.goldbach_gaps_polylog` similarly gives an even represented `m` in a short interval, with no control of either summand window.
* `WindowOneEighteenth.one_eighteenth` and `ShortWindowPowerExceptions` are exceptional-set cardinality bounds with existential constants. They do not show zero exceptions at a fixed interval of length `H=10^18`.
* finite post-boundary certificates around `4*10^18` use small prime anchors and therefore violate `p∈I`.

## Formal disjointness certificate

`lean/scratch/mixed-circle/CentralWindowDisjoint.lean` compiles under Lean 4.36.0 and imports `MixedOrthogonality`. It proves

```lean
theorem central_lower_exceeds_I
    {n p : ℕ} (hn : n ∈ Finset.Icc L C) (hp : p ∈ I) : ¬ n ≤ 3 * p

theorem no_central_witness_in_I
    {n p : ℕ} (hn : n ∈ Finset.Icc L C) (hp : p ∈ I) :
    ¬ (n ≤ 3 * p ∧ 3 * p ≤ 2 * n)
```

The proof is the exact numerical inequality `3H<L`, with `p≤H` and `L≤n`. Thus all central-third inputs are geometrically disjoint from `I`.

## Corrected numerical scale and certified witnesses

The script `scripts/compute/window_pair_probe.py` now samples the
`250,000,000,000,000,000` odd positions of `I` uniformly with replacement.
The old estimates used the full integer population and were about twice
too high. With seed 20261219 and 200,000 draws per target, the rerun gave

| n | pair hits | estimated pairs |
|---|---:|---:|
| L | 337 | 421,250,000,000,000 |
| L+2 | 715 | 893,750,000,000,000 |
| (L+C)/2 | 286 | 357,500,000,000,000 |
| C-2 | 286 | 357,500,000,000,000 |
| C | 433 | 541,250,000,000,000 |

These estimates do not give lower bounds. See the
[million-sample rerun and the separate Lean certificate](window-pair-route-2026-12-19.md).
The Lean certificate proves four distinct pairs at each of these five targets.

## Geometry beyond the central third

`lean/scratch/mixed-circle/WindowSquareExclusion.lean` also compiles and proves

```lean
theorem first_window_square_exceeds_target
    {n p : ℕ} (hn : n ∈ Finset.Icc L C) (hp : p ∈ I) : n < p ^ 2
```

The numerical proof uses `p>5·10^17` and `n≤4·10^18`, so it formally excludes the `p^2≤n` witness condition from `DigitalUnbalancedPrime`.
`lean/scratch/mixed-circle/AsymmetricWindowGeometry.lean` compiles and proves every prescribed pair is genuinely asymmetric:

```lean
theorem prescribed_pair_asymmetric
    {n p : ℕ} (hn : n ∈ Finset.Icc L C) (hp : p ∈ I) :
    3 * p < n ∧ 2 * n < 3 * (n - p)
```

Thus the first summand lies below `n/3` and the complementary prime above `2n/3`.
