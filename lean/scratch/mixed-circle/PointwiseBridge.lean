import MixedOrthogonality

set_option maxRecDepth 100000

open MeasureTheory Finset
namespace MixedCircle
noncomputable section

/-
  The major-arc floor and the signed-complement target have a short,
  fully formal pointwise consequence.  This isolates the analytic input
  still missing from the frozen task: a strict lower bound for the signed
  complement at the same n.
-/
theorem mass_pos_of_major_and_signed {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : (H : ℝ) / 4 ≤ coeff (arcs 105) n)
    (hsigned : -(H : ℝ) / 4 <
      coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n) :
    0 < mass n := by
  rw [signed_identity hn (by decide : 105 ≤ 1050)] at hsigned
  linarith

theorem constrained_prime_pair_of_major_and_signed {n : ℕ}
    (hn : n ∈ Finset.Icc L C)
    (hmajor : (H : ℝ) / 4 ≤ coeff (arcs 105) n)
    (hsigned : -(H : ℝ) / 4 <
      coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n) :
    ∃ p : ℕ, p ∈ I ∧ Nat.Prime p ∧ n - p ∈ J ∧ Nat.Prime (n-p) := by
  have hm : 0 < mass n := mass_pos_of_major_and_signed hn hmajor hsigned
  have hne : (pairs n).Nonempty := by
    by_contra h
    have he : pairs n = ∅ := not_nonempty_iff_eq_empty.mp h
    rw [he] at hm
    simp [mass] at hm
  obtain ⟨p, hp⟩ := hne
  have hp' : p ∈ I.filter Nat.Prime := (Finset.mem_filter.mp hp).1
  have hprime : Nat.Prime p := (Finset.mem_filter.mp hp').2
  have hqprime : Nat.Prime (n-p) := (Finset.mem_filter.mp hp).2
  have hqJ : n-p ∈ J := (reflection hn (Finset.mem_filter.mp hp').1).2
  exact ⟨p, (Finset.mem_filter.mp hp').1, hprime, hqJ, hqprime⟩

end
end MixedCircle

#print axioms MixedCircle.mass_pos_of_major_and_signed
#print axioms MixedCircle.constrained_prime_pair_of_major_and_signed
