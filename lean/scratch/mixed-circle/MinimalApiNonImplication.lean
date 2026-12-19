import Mathlib.Tactic.Primality
import Mathlib.Data.Nat.Prime.Basic

namespace Conjectures.Goldbach

def MinimalPair (n p q : ℕ) : Prop :=
  p + q = n ∧ Nat.Prime p ∧ Nat.Prime q ∧
    ∀ r : ℕ, Nat.Prime r → r < p → ¬ Nat.Prime (n - r)

def InFirstWindow (H p : ℕ) : Prop := H / 2 < p ∧ p ≤ H

/-- A full table of pointwise minimal partitions encodes the primes.
    Published aggregate counts of the minimal prime 3 lack those individual bits. -/
theorem minimal_three_iff_prime {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    MinimalPair (m + 3) 3 m ↔ m.Prime := by
  refine ⟨fun h => h.2.2.1, fun hp => ⟨by omega, Nat.prime_three, hp, ?_⟩⟩
  intro r hr hlt hprime
  have h2 := hr.two_le
  rcases hprime.eq_two_or_odd with h | h <;> omega

/-- A minimal partition of a target in [L,C] with small first prime cannot
    serve in either order as a representation in the two given windows. -/
theorem minimal_small_pair_outside_windows {n p q : ℕ}
    (hn : 13 * 2^58 ≤ n) (h : MinimalPair n p q) (hp : p ≤ 9781) :
    ¬ InFirstWindow (10^18) p ∧ ¬ InFirstWindow (10^18) q ∧
      4 * 10^18 - 10^18 / 2 - 1 < q := by
  have hsum := h.1
  unfold InFirstWindow
  omega

private theorem prime_L_sub_three : Nat.Prime 3746994889972252669 := by
  primality (cert := .witnesses [
    .lucas { root := 10, primeFactors := [2, 3, 2161, 2580887, 55985827] },
    .lucas { root := 23, primeFactors := [2, 3, 5] },
    .lucas { root := 5, primeFactors := [2, 7, 11, 16759] },
    .lucas { root := 3, primeFactors := [2, 3, 7, 19] },
    .lucas { root := 2, primeFactors := [2, 3, 13, 193, 3719] },
    .lucas { root := 7, primeFactors := [2, 11, 13] }
  ])

/-- This is the actual left endpoint of the finite-circle interval. -/
theorem target_endpoint_minimal_pair_outside_window :
    MinimalPair (13 * 2^58) 3 (13 * 2^58 - 3) ∧
      ¬ InFirstWindow (10^18) 3 := by
  have hp := (minimal_three_iff_prime (m := 3746994889972252669)
    (by decide) (by decide)).2 prime_L_sub_three
  exact ⟨hp, by unfold InFirstWindow; omega⟩

theorem minimal_output_does_not_imply_window :
    ∃ n p q : ℕ, 13 * 2^58 ≤ n ∧ n ≤ 4 * 10^18 ∧ n % 2 = 0 ∧
      MinimalPair n p q ∧ ¬ InFirstWindow (10^18) p := by
  exact ⟨13 * 2^58, 3, 13 * 2^58 - 3, le_rfl, by decide, by decide,
    target_endpoint_minimal_pair_outside_window⟩

#print axioms minimal_output_does_not_imply_window
#print axioms minimal_small_pair_outside_windows
end Conjectures.Goldbach
