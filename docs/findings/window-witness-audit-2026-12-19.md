# Window-pair witness audit

## Scope

This note audits the two local Lean files

- `lean/scratch/mixed-circle/WindowPairWitnesses.lean`
- `lean/scratch/mixed-circle/WindowPairAggregate.lean`

The official conjecture file is unchanged.

## Verified pointwise witnesses

`WindowPairWitnesses.lean` proves a pointwise lower bound only for the five
targets in

```text
n = L, L + 2, (L + C) / 2, C - 2, C.
```

Its theorem is

```text
count_bound {n : ℕ}
  (hn : n = L ∨ n = L + 2 ∨ n = (L + C) / 2 ∨ n = C - 2 ∨ n = C) :
  4 ≤ (pairs n).card
```

For each of these five values, the file supplies four explicit primes in the
first window and four certified complementary primes.  The primality claims
are checked by Lean's witness certificates.  The derived mass estimate is

```text
mass_bound {n : ℕ} hn : 1737.08 * 4 ≤ mass n.
```

These statements give strict nonemptiness for five sample targets only.

## Verified aggregate statements

`WindowPairAggregate.lean` defines `targets = (Icc L C).filter Even` and proves

```text
aggregate_floor :
  396000000000000 * 183000000000000
    ≤ ∑ n ∈ targets, (pairs n).card
```

The aggregate is obtained by injecting pairs `(q,p)` from a prime interval
`Q` and its associated interval `P q` into the disjoint union of the target
pair sets.  The same file proves only aggregate or exceptional-subset
consequences:

```text
exists_large_count :
  ∃ n ∈ targets, 570000000000 ≤ (pairs n).card

many_large_counts :
  2200000000000 ≤
    (targets.filter (fun n => 100000000000 ≤ (pairs n).card)).card

aggregate_mass :
  125000000000000000000000000000000
    ≤ ∑ n ∈ targets, mass n

many_large_masses :
  2200000000000 ≤
    (targets.filter (fun n => 173708000000000 ≤ mass n)).card
```

No theorem in this file has a universal conclusion of the form
`∀ n ∈ targets, 0 < (pairs n).card` or a positive lower bound for every
individual target.

## Remaining pointwise gap

The injection and the prime-count floors control a sum over all target
values.  They permit concentration of the total mass on a subset of targets,
so they do not imply a prescribed-window Goldbach representation for each
even `n`.  The four-/five-factor sieve files similarly produce many
almost-prime positions.  Their parity obstruction prevents replacing those
positions by true prime pairs without an additional pointwise input.

Thus the route-one input still missing for the original conjecture is a
uniform theorem

```text
∀ n ∈ targets, 0 < (pairs n).card
```

or a stronger explicit lower bound.  The five certified witnesses and the
aggregate estimates cannot be combined to obtain this statement.
