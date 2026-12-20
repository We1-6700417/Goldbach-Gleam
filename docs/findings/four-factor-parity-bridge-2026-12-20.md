# Two-sided four-factor parity bridge

The four-window sieve proves a pointwise lower bound for positions in the
prescribed windows where both integers have at most four prime factors counted
with multiplicity. This candidate count does not identify prime-prime
positions.

## Exact identity

For every finite set `S` for which both `p` and `n-p` are greater than one and
have at most four prime factors, the verified theorem
`two_sided_four_factor_identity` gives the termwise formula

`1_{p,n-p prime} = (1-lambda(p))(1-lambda(n-p))/4`

` - 1_{Omega(p)=3}(1-lambda(n-p))/2`

` - 1_{Omega(n-p)=3}(1-lambda(p))/2`

` + 1_{Omega(p)=3}1_{Omega(n-p)=3}`.

Here `lambda` is the Liouville function and `Omega` is the prime-factor
count. Summing this identity over `S` is exact. It introduces Liouville and
three-factor correlation terms that are absent from the four-factor count.

## Parity obstruction

The kernel-checked theorem `four_factor_count_does_not_force_prime_pair`
uses `n = 24` and `S = {9}`. Both `9` and `15` have at most four prime
factors, while neither is prime. A positive candidate count with the same
factor-count hypotheses therefore does not imply a prime-prime pair.

For the target, `pointwise_four` supplies at least `1.221e15` candidates, or
`2.5e15` when `3 ∣ n`. To use these numbers in the original theorem one still
needs explicit bounds for the Liouville terms and the two three-factor terms
in the displayed identity. No such pointwise bounds are present in the
allowed modules.

## Verification

The source is
`lean/scratch/mixed-circle/FourFactorParityBridge.lean`.
It compiles with Lean 4.36.0 and its printed theorem dependencies are only
`propext`, `Classical.choice`, and `Quot.sound`.
