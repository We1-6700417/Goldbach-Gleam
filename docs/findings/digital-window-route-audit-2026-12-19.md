# Digital unbalanced route versus the prescribed window

This note records a route check for the finite mixed-circle target.  The
DigitalUnbalancedPrime development is useful for a small-prime window, but its
pointwise conclusion does not apply to the prescribed first window.

## Exact geometric mismatch

The target window is

\[
 I=(H/2,H],\qquad H=10^{18},
\]

and every target satisfies `n <= C = 4*10^18`.  Hence a target-window prime
`p` satisfies

\[
 5\cdot 10^{17}<p,
 \qquad n\le 4\cdot10^{18}< (5\cdot10^{17})^2 < p^2.
\]

The kernel-checked theorem
`MixedCircle.first_window_square_exceeds_target` proves this inequality.
DigitalUnbalancedPrime instead defines its pair predicate with the extra
condition `p^2 <= n`.  Thus a pair in `I` can never witness
`DigitalUnbalanced.HasSmallPair n`.

The same development uses `hfit : (2*W)^2 <= t` in
`u_prime_coefficient_zero` and `row_bound_of_model`.  Taking `W=H/2` and
`t=n` would require `H^2 <= n`, while `n <= 4H`.  The required inequality is
therefore false by many orders of magnitude.

## What survives after removing the square condition

The interval geometry itself is compatible.  If `W=H/2`, `t=n`, and `z=0`,
then `u_geometry` places

\[
q=n-p\in[n-H,n-1],
\]

which is contained in the prescribed second window after using
`L <= n <= C` and `p > H/2`.  A new pointwise theorem would still need to
replace `HasSmallPair` by the exact predicate

\[
\exists p\in(H/2,H],\quad p\text{ and }n-p\text{ prime}.
\]

The available `u_sup_bound` requires two explicit prime-window approximation
inputs.  `small_window_approx` supplies only an eventual approximation for the
first window, while the resulting `row_bound_of_model` is an exceptional-set
estimate.  No theorem in the current import set turns this into a statement
for every target `n` at the fixed height `H=10^{18}`.

## Consequence for the three-route closure

The mixed-circle closure theorem remains valid conditionally.  The missing
input is still a pointwise prescribed-window prime-pair lower bound, a
pointwise major-arc error budget, or a direct phase-sensitive minor-arc
estimate.  DigitalUnbalancedPrime supplies none of these at the required
window and scale.
