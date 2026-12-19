# Three-route progress report

Date: 2026-12-19

## Route 1: exact-window prime pairs

The Lean geometry certificate proves that the reflected admissible `p` range
is exactly `I` and has cardinality `5·10^17`. A deterministic 64-bit
Miller–Rabin probe estimates `7.2·10^14` to `1.67·10^15` pairs at four
representative targets. The independent-prime integral is about
`2.85·10^14`, while the formal bridge needs `1.4392·10^14` pairs.

These are scale checks only. A lower-bound sieve has the usual parity
obstruction, and no imported theorem gives the required binary correlation
for every target.

## Route 2: major arcs

`MajorArcTrivialBound.lean` proves the uniform energy estimate

```
|coeff U n| ≤ 117 H
```

for every measurable `U ⊆ [0,1]`. For `U=M(105)` this is about
`1.17·10^20`, whereas the bridge needs an upper bound below
`5.000005536·10^17`, a factor of about `234` smaller. This rules out an
absolute-value Parseval proof. Arithmetic cancellation from explicit AP
estimates is still required.

## Route 3: direct complement

`MinorDirectCoarse.lean` proves the direct lower bound `-117H` and a finite
countermodel showing that the existing average box inequalities do not imply
the pointwise threshold `-H/4`. `NearbyGood.lean` strengthens this by proving
many shifted good positions and an in-range even witness for the lower
subrange. The witness can be shifted by up to
`16(width-1)=2.4·10^17`, so it does not identify the original target.

## Joint conclusion

The exact Fourier reduction and all elementary numerical bridges are now
kernel checked. The unresolved obligation is genuinely binary and pointwise.
Any complete proof must add either an exact-window prime-pair lower bound, a
mixed major-arc upper bound with cancellation, or a new pointwise minor-arc
estimate. The official target file remains unchanged because none of these
inputs has been proved.
