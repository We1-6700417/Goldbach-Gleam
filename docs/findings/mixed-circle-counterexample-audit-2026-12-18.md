# Counterexample audit for finite-circle mixed signed complement

Date: 2026-12-18

## Exact logical reduction

For `L <= n <= C`, every `p in I` satisfies `p <= n` and `n-p in J`. The full-unit integral therefore equals the weighted prime-pair mass

```
mass(n) = sum_{p in I, p and n-p prime} log p * log (n-p).
```

Since `M(105) subset M(1050) subset [0,1]`, additivity of the set integral gives

```
coeff(M(1050) \\ M(105), n) + coeff([0,1] \\ M(1050), n)
  = mass(n) - coeff(M(105), n).
```

Thus a counterexample must have

```
coeff(M(105), n) - mass(n) >= H/4.
```

Assume the major-arc floor `H/4 <= coeff(M(105), n)` on the
same range. Consequently, the target strict inequality would force
`0 < mass(n)`. Every summand of `mass(n)` is nonnegative and is positive
exactly on a pair with `p in I`, `p` prime, and `n-p` prime. The target
therefore entails a pointwise windowed Goldbach statement for every even
`n` in `[L,C]`. The ordinary finite Goldbach computation up to `4*10^18`
does not preserve this prescribed summand window and cannot serve as that
missing input.

The [pointwise major-arc estimate](major105.md) supplies the floor on paper. Its analytic inputs have not been formalized here.

The endpoint `J=[L-H, C-H/2-1]` is exactly what is needed: the strict lower endpoint of `I` gives `p >= H/2+1`, so `n-p <= C-H/2-1`; at `n=L`, `p <= H` gives `n-p >= L-H`.

## Sanity checks

- The arc definition includes `t in [0,1]`, so endpoint intervals around `0/1` and `1/1` are truncated. This agrees with the statement that `M(B) subset [0,1]`.
- Rational centers are reduced by `gcd(a,d)=1`; duplicate representations therefore do not change the union.
- The real-part convention is harmless on the full unit interval because integer-frequency integrals are real Kronecker deltas. On partial arcs it is correctly retained.
- Set differences are measurable and nested, so no sign ambiguity occurs.

## Heuristic singular-factor search

`scripts/compute/singular_tail_repro.py` evaluates

```
G_105(n) = sum_{q <= 105, squarefree} mu(q)^2 c_q(n) / phi(q)^2
```

and compares it with the standard mixed Goldbach singular factor

```
S(n) = 2*C_2 * product_{p|n,p>2} (p-1)/(p-2).
```

A 5000-sample search in the target-sized range found maximum `G_105-S` about `0.0485`; a targeted highly divisible sample reached `0.0646`. These are far below the normalized margin `0.5` corresponding to `H/4` after the `H/2` overlap factor. The script is heuristic only and ignores finite-prime/minor-arc errors.

## Small-scale caution

Direct finite-prime models with small `H` can violate the analogous inequality when `B/H` is much larger than `105/H` in the target. This is an expected scaling artifact, not evidence against the stated constants. No counterexample was found for the target scaling.
