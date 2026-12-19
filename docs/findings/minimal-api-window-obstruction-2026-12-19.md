# Minimal Goldbach API does not certify the prescribed high-prime window

Date: 2026-12-19

## Public data checked

The public Goldbach Verification Network at `goldbach.net01.io` advertises a live verification of even integers and a raw `/board` progress endpoint. The associated live paper describes the statistic

`p(n) = the smallest prime p such that n-p is prime`,

and reports the companion `q=n-p`. Its algorithm and the Oliveira--e Silva--Herzog--Pardi computation are explicitly based on finding one minimal partition, with a small prime `p` and a large prime `q`. The published tables contain minimal-partition records, prime-gap counts, and twin-prime counts.

No endpoint was found for an exact two-prime count at a prescribed target `n`, nor for a count restricted to

`I=(5*10^17,10^18]` and `J=[L-H,C-H/2-1]`.

The `/board` path is a progress/statistics feed. It does not return the complete pair list for each even target. The live paper's data are therefore insufficient for the pointwise window mass required by the finite-circle lemma.

## Formal obstruction

`lean/scratch/mixed-circle/MinimalApiNonImplication.lean` is kernel-checked with Lean 4.36.0 and the repository `LEAN_PATH`. It defines a minimal-pair predicate and proves

```lean
∃ n p q, MinimalPair n p q ∧ ¬ InFirstWindow (10^18) p
```

by the explicit witness `n=6`, `p=q=3`. Thus even a complete minimal-partition oracle logically implies only existence of some pair with minimal first prime, and cannot imply that the first prime belongs to the high window `I`. This is a structural implication failure, independent of the numerical range.

## Consequence for the target

The public OHP/net01 computation may verify ordinary Goldbach representations, but it cannot supply either

* a lower bound for `#{p∈I : p and n-p are prime}` for every `L≤n≤C`, or
* the exact weighted mass `mass(n)` in the mixed-circle identity.

An exact-window pair-count theorem or a new certified sieve computation remains necessary.
