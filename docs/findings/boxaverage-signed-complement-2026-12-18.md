# Box-average certificate for the mixed signed complement

Date: 2026-12-18

## Verified artifact

`lean/scratch/mixed-circle/BoxAverage.lean` compiles with the pinned Lean 4.36.0 toolchain and the local mathlib build. The checked command used `-DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072`.

The file proves the following chain.

1. On the complement of `M(105)`, the geometric box has norm at most `1/3`. The proof uses the distance from every rational with denominator at most 105 and the finite geometric-series identity.
2. Parseval and the elementary bound `ab ≤ a²+b²/4` give
   `|smooth k n| ≤ 117 H (1/3)^k`.
3. A translation identity gives
   `smooth (k+1) n` as the average of `smooth k (n+2*j)` over a block of length `15000000000000000`.
4. Iterating the averaging identity seven times and applying a counting lemma yields, for every natural `n`, some `s ≤ 7*(width-1)` for which at least `29600000000000` values of `j` satisfy
   `smooth 0 (n+2*s+2*j) > -H/4`.

The imported `MixedOrthogonality.lean` separately verifies that, for `L ≤ n ≤ C`, the requested expression is exactly

```text
mass(n) - coeff(M(105), n)
```

where `mass(n)` is the nonnegative weighted count of prime pairs in the two prescribed windows. Thus the box certificate gives a genuine long-block average result for the requested signed expression after identifying `smooth 0` with the complement coefficient.

## Boundary of the result

The final theorem in the prompt quantifies over every even `n` in `[L,C]`. The box argument only gives many successful even values in a long block. The missing input is a pointwise lower bound for the actual mixed-window prime-pair mass, or an equivalent pointwise minor-arc estimate. GRH progression estimates in the local catalogue control individual residue-class sums and do not control this binary convolution pointwise. The verified short-interval Goldbach density theorem has the same limitation.

The existing finite-circle major-arc modules provide a conditional major-arc model floor and a prime-power replacement estimate. They do not supply the missing pointwise prime-pair lower bound for this exact pair of windows.
