import FourWindowFinal
import Conjectures.Goldbach.RoughFifthBridge

open scoped BigOperators
open Finset

namespace MixedCircle.Wheel.FourWindow

/-!
The four-factor sieve produces a large candidate set.  This lemma isolates
the exact parity identity needed to turn that set into genuine prime pairs.
It is deliberately stated for an arbitrary finite set, so the missing input
cannot be hidden in the definition of the sieve set.
-/
theorem four_factor_parity_identity
    (S : Finset ℕ) (n : ℕ)
    (hS : ∀ p ∈ S, 1 < n - p ∧
      ArithmeticFunction.cardFactors (n - p) ≤ 4) :
    2 * ((S.filter (fun p => Nat.Prime (n-p))).card : ℝ) =
      (S.card : ℝ) -
        ∑ p ∈ S, (ArithmeticFunction.liouville (n-p) : ℝ) -
        2 * ((S.filter (fun p => ArithmeticFunction.cardFactors (n-p) = 3)).card : ℝ) := by
  have hpt : ∀ p ∈ S,
      2 * (if Nat.Prime (n-p) then (1:ℝ) else 0) =
        (1:ℝ) - (ArithmeticFunction.liouville (n-p) : ℝ) -
          2 * (if ArithmeticFunction.cardFactors (n-p) = 3 then (1:ℝ) else 0) := by
    intro p hp
    obtain ⟨hm, hK⟩ := hS p hp
    have hm0 : n-p ≠ 0 := by omega
    have hlen : 1 ≤ ArithmeticFunction.cardFactors (n-p) :=
      ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hm
    have hprime : Nat.Prime (n-p) ↔ ArithmeticFunction.cardFactors (n-p) = 1 :=
      ArithmeticFunction.cardFactors_eq_one_iff_prime.symm
    have hL : (ArithmeticFunction.liouville (n-p) : ℝ) =
        (-1:ℝ) ^ ArithmeticFunction.cardFactors (n-p) := by
      rw [ArithmeticFunction.liouville_apply (n := n-p) hm0]
      push_cast
      ring
    rw [hL]
    interval_cases hk : ArithmeticFunction.cardFactors (n-p) <;>
      norm_num [hprime, hk]
  have hcard1 : ((S.filter (fun p => Nat.Prime (n-p))).card : ℝ) =
      ∑ p ∈ S, (if Nat.Prime (n-p) then (1:ℝ) else 0) := by
    exact Finset.natCast_card_filter _ _
  have hcard3 : ((S.filter (fun p => ArithmeticFunction.cardFactors (n-p) = 3)).card : ℝ) =
      ∑ p ∈ S, (if ArithmeticFunction.cardFactors (n-p) = 3 then (1:ℝ) else 0) := by
    exact Finset.natCast_card_filter _ _
  have hcardS : (S.card : ℝ) = ∑ _p ∈ S, (1:ℝ) := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    rfl
  rw [hcard1, hcard3, hcardS]
  calc
    2 * ∑ p ∈ S, (if Nat.Prime (n-p) then (1:ℝ) else 0) =
        ∑ p ∈ S, 2 * (if Nat.Prime (n-p) then (1:ℝ) else 0) := by
      rw [Finset.mul_sum]
    _ = ∑ p ∈ S, ((1:ℝ) - (ArithmeticFunction.liouville (n-p) : ℝ) -
          2 * (if ArithmeticFunction.cardFactors (n-p) = 3 then (1:ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact hpt p hp
    _ = (∑ _p ∈ S, (1:ℝ)) -
          ∑ p ∈ S, (ArithmeticFunction.liouville (n-p) : ℝ) -
          2 * ∑ p ∈ S, (if ArithmeticFunction.cardFactors (n-p) = 3 then (1:ℝ) else 0) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

/- A numerical form useful with `pointwise_four`.  It exposes exactly the
   Liouville and three-factor estimates still needed after the sieve. -/
theorem four_factor_prime_count_lower
    (S : Finset ℕ) (n : ℕ)
    (hS : ∀ p ∈ S, 1 < n - p ∧
      ArithmeticFunction.cardFactors (n - p) ≤ 4)
    {C L T : ℕ}
    (hC : C ≤ S.card)
    (hL : |∑ p ∈ S, (ArithmeticFunction.liouville (n-p) : ℝ)| ≤ (L : ℝ))
    (hT : ((S.filter (fun p => ArithmeticFunction.cardFactors (n-p) = 3)).card : ℝ) ≤ (T : ℝ)) :
    ((C : ℝ) - (L : ℝ) - 2 * (T : ℝ)) / 2 ≤
      ((S.filter (fun p => Nat.Prime (n-p))).card : ℝ) := by
  have hid := four_factor_parity_identity S n hS
  have hsum : (C : ℝ) - (L : ℝ) - 2 * (T : ℝ) ≤
      2 * ((S.filter (fun p => Nat.Prime (n-p))).card : ℝ) := by
    have hC' : (C : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hC
    have hLbounds := abs_le.mp hL
    have hL' : -(L : ℝ) ≤ ∑ p ∈ S, (ArithmeticFunction.liouville (n-p) : ℝ) := hLbounds.1
    have hLupper : ∑ p ∈ S, (ArithmeticFunction.liouville (n-p) : ℝ) ≤ (L : ℝ) := hLbounds.2
    have hT' : ((S.filter (fun p => ArithmeticFunction.cardFactors (n-p) = 3)).card : ℝ) ≤ (T : ℝ) := hT
    rw [hid]
    linarith
  linarith

/- The genuine four-factor sieve is two-sided.  The following exact identity
   displays all parity terms required to extract prime-prime pairs. -/
theorem two_sided_four_factor_identity
    (S : Finset ℕ) (n : ℕ)
    (hS : ∀ p ∈ S, 1 < p ∧ 1 < n-p ∧
      ArithmeticFunction.cardFactors p ≤ 4 ∧
      ArithmeticFunction.cardFactors (n-p) ≤ 4) :
    ∑ p ∈ S, (if Nat.Prime p ∧ Nat.Prime (n-p) then (1:ℝ) else 0) =
      ∑ p ∈ S, ((1 - (ArithmeticFunction.liouville p : ℝ)) *
          (1 - (ArithmeticFunction.liouville (n-p) : ℝ)) / 4
        - (if ArithmeticFunction.cardFactors p = 3 then (1:ℝ) else 0) *
          (1 - (ArithmeticFunction.liouville (n-p) : ℝ)) / 2
        - (if ArithmeticFunction.cardFactors (n-p) = 3 then (1:ℝ) else 0) *
          (1 - (ArithmeticFunction.liouville p : ℝ)) / 2
        + (if ArithmeticFunction.cardFactors p = 3 then (1:ℝ) else 0) *
          (if ArithmeticFunction.cardFactors (n-p) = 3 then (1:ℝ) else 0)) := by
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpbig, hqbig, hp4, hq4⟩ := hS p hp
  have hprime_indicator (m : ℕ) (hm : 1 < m)
      (h4 : ArithmeticFunction.cardFactors m ≤ 4) :
      (if Nat.Prime m then (1:ℝ) else 0) =
        (1 - (ArithmeticFunction.liouville m : ℝ)) / 2 -
          (if ArithmeticFunction.cardFactors m = 3 then (1:ℝ) else 0) := by
    have hm0 : m ≠ 0 := by omega
    have hlen : 1 ≤ ArithmeticFunction.cardFactors m :=
      ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hm
    have hprime : Nat.Prime m ↔ ArithmeticFunction.cardFactors m = 1 :=
      ArithmeticFunction.cardFactors_eq_one_iff_prime.symm
    have hL : (ArithmeticFunction.liouville m : ℝ) =
        (-1:ℝ) ^ ArithmeticFunction.cardFactors m := by
      rw [ArithmeticFunction.liouville_apply (n := m) hm0]
      push_cast
      ring
    rw [hL]
    interval_cases hk : ArithmeticFunction.cardFactors m <;>
      norm_num [hprime, hk]
  have hpind := hprime_indicator p hpbig hp4
  have hqind := hprime_indicator (n-p) hqbig hq4
  have hleft : (if Nat.Prime p ∧ Nat.Prime (n-p) then (1:ℝ) else 0) =
      (if Nat.Prime p then (1:ℝ) else 0) *
        (if Nat.Prime (n-p) then (1:ℝ) else 0) := by
    by_cases hpp : Nat.Prime p <;> by_cases hqq : Nat.Prime (n-p) <;>
      simp [hpp, hqq]
  rw [hleft, hpind, hqind]
  ring

theorem four_factor_count_does_not_force_prime_pair :
    ∃ (S : Finset ℕ) (n : ℕ),
      S.card = 1 ∧
      (∀ p ∈ S, 1 < p ∧ 1 < n-p ∧
        ArithmeticFunction.cardFactors p ≤ 4 ∧
        ArithmeticFunction.cardFactors (n-p) ≤ 4) ∧
      ¬ (∃ p ∈ S, Nat.Prime p ∧ Nat.Prime (n-p)) := by
  refine ⟨{9}, 24, by simp, ?_, ?_⟩
  · intro p hp
    have hp9 : p = 9 := by simpa using hp
    subst p
    norm_num [ArithmeticFunction.cardFactors_apply]
  · rintro ⟨p, hp, hpp, hqq⟩
    have hp9 : p = 9 := by simpa using hp
    subst p
    norm_num [Nat.prime_def_lt] at hpp

end MixedCircle.Wheel.FourWindow

#print axioms MixedCircle.Wheel.FourWindow.four_factor_parity_identity
