# Minor-arc average versus pointwise coefficient

`lean/scratch/mixed-circle/MinorAveragePointwiseObstruction.lean` is a
kernel-checked logical obstruction for the box-average route.

The existing estimates provide a uniform upper bound

```text
smooth 0 m ≤ 40 H
```

and, after the first box average, a lower bound on the average of shifted
values such as

```text
-(18/1000) H ≤ (1/width) * Σ_{j < width} smooth 0 (n + 2 j).
```

The new theorem constructs an abstract sequence `f` on the same block with

```text
f 0 = -40 H,
f j = 0                 (j > 0).
```

It proves, in Lean, that every entry satisfies `f j ≤ 40 H`, the block average
still satisfies the displayed lower bound, while

```text
¬ (-(H : ℝ) / 4 < f 0).
```

The certificate therefore shows that the average and one-sided upper bound
alone cannot transfer the minor-arc lower bound to the specified centre.  A
separate phase-regularity estimate, or a direct pointwise minor-arc estimate,
is logically necessary.  The official target remains unchanged.
