# Direct complement route: verified coarse bound and an abstract obstruction

Date: 2026-12-19

## Exact identification

`MinorDirectCoarse.lean` verifies

```text
smooth 0 n = coeff (unit \ arcs 105) n
```

by unfolding `outside`, `smooth`, and `coeff`. Therefore the requested signed expression, after the previously checked `signed_identity`, is exactly the un-smoothed complement coefficient `smooth 0 n`.

## What Parseval gives directly

The theorem `smooth_bound 0 n` yields

```text
|smooth 0 n| ≤ 117 * H
```

and hence the verified lower bound

```text
-(117 * H) ≤ coeff (unit \ arcs 105) n.
```

The target threshold is `-H/4`, while Lean verifies `H/4 < 117*H`. Thus this direct energy estimate misses by a factor 468.

## Why the existing box average cannot be upgraded formally

`average_not_pointwise` constructs a two-point real sequence

```text
f(0) = -H,  f(1) = H
```

which satisfies all of the abstract inequalities used by the box descent/counting argument:

```text
-(18/1000) H ≤ (f(0)+f(1))/2,
∀ i, |f(i)| ≤ 117 H,
```

while `f(0) ≤ -H/4`. This is a kernel-checked finite countermodel to the implication “average lower bound + uniform absolute bound implies pointwise lower bound”. The actual sequence `smooth 0 (n+2j)` has additional arithmetic structure, but that structure is absent from the current box lemmas. A pointwise minor-arc estimate or a new arithmetic correlation input is required.

## Verification

With Lean 4.36.0 and the mixed-circle `LEAN_PATH`,

```text
lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 \
  lean/scratch/mixed-circle/MinorDirectCoarse.lean
```

exits successfully.
