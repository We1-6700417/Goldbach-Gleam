# What the minimal Goldbach tables can certify

Date 2026-12-19

## Published data

[Oliveira e Silva's computation page](https://sweet.ua.pt/tos/goldbach.html)
describes counting the frequency and first use of each smaller prime in a
minimal Goldbach partition for blocks of 10^12 integers. The
[Goldbach Verification Network](https://goldbach.net01.io/) extends the
verification above 4·10^18. Its [statistics page](https://goldbach.net01.io/paper)
lists the prior maximum smaller prime as 9781. The new target range begins
at C. Only C itself can overlap the present interval [L,C].
No public table of per-target counts in the mixed windows was identified.
The review covered published descriptions, without a full inventory of
server functions. Bibliographic details are in
[papers/window-minimal-partitions.bib](../../papers/window-minimal-partitions.bib).

## Two different uses of minimal representations

For n ≥ L, any minimal pair p+q=n with p ≤ 9781 has p ≤ H/2 and
q > C-H/2-1. Neither ordering of that pair contributes to the requested
mass. This implication uses 9781 as a hypothesis. The verification record
itself is external.

At the actual endpoint L, Lean proves the minimal representation

    3 + 3746994889972252669 = 3746994889972252672.

The Lucas certificates prove the large summand prime. The only smaller
possible first prime is 2, whose complement is even and greater than 2.
The separate file WindowPairWitnesses.lean gives four other representations of
L within the prescribed windows. Thus the small minimum does not exclude
other valid pairs.

A **complete pointwise table** would be useful. For any odd m ≥ 3,

    MinimalPair (m + 3) 3 m ↔ Nat.Prime m.

Therefore knowing which even targets have minimum 3 would recover the
prime indicators of all odd m in I and J. Both m+3 ranges are below C.
The frequency and first occurrence of 3 in each block do not supply these
individual indicators. One would still have to certify the reflected
correlation for every target.

[MinimalApiNonImplication.lean](../../lean/scratch/mixed-circle/MinimalApiNonImplication.lean)
proves the equivalence, the small-prime geometric implication, and the
endpoint minimum with Lean 4.36.0. The endpoint lies in the original target
range. None of these statements asserts that the original inequality fails.
