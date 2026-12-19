# Chen / RoughFifth window audit

The available Chen and RoughFifth modules do not provide the pointwise prime-pair input needed by the finite-circle target.

## ChenOppositeShifts

`Conjectures.Goldbach.ChenOppositeShifts` has the quantifier shape

```text
∃ δ C T, 0 < δ < 1 ∧ 0 < C ∧ ∀ X ≥ T,
  card { n ∈ [X,2X] : n % 6 = 0 and no admissible shifted almost-prime pair } ≤ C X^(1−δ).
```

The admissible pair has one prime whose shift by `+2` has at most two prime factors and one prime whose shift by `−2` has at most two prime factors. This is an exceptional-set density result. It does not give every target `n`, does not give two unshifted primes, and does not constrain a summand to `I=(H/2,H]`.

`ChenCubicResidueSummands` has the same exceptional-set shape with additional mod-91 cubic-residue conditions. It also only produces shifted almost-prime data.

## RoughFifthMass

`Conjectures.Goldbach.RoughFifthMass` gives an eventual average lower bound for

```text
C(N) = { p : p prime, N < 3p < 2N,
         1 < N−p, N < minFac(N−p)^5 }.
```

The partner `N−p` is only 5-rough. It is not asserted to be prime. More importantly, the left endpoint is disjoint from the target window. Since

```text
3 H < L
```

if `N ≥ L` and `p ≤ H`, then `N < 3p ≤ 3H < L ≤ N`, a contradiction.

The Lean file `lean/scratch/mixed-circle/WindowChenDisjoint.lean` verifies the numerical inequalities and the disjointness lemma `roughFifth_left_disjoint`. It also verifies that a Chen `boxTargets` pair in `inWindow N p` cannot have `p ≤ H` when its target is at least `L`, using `7 H < 2 L`.

## CentralPrimeAlmostPrimeSeven

`Conjectures.Goldbach.CentralPrimeAlmostPrimeSeven` counts a prime against a squarefree partner with at most seven prime factors in a prime-square parametrization. Its output is neither a two-prime Goldbach representation nor the asymmetric interval `(H/2,H]`.

Consequently none of these modules supplies the missing pointwise lower bound

```text
∀ n ∈ [L,C], n even,
  #{ p ∈ (H/2,H] : p and n−p are prime } > 0.
```

This is a window mismatch and a parity/pointwise gap, rather than a missing constant conversion.
