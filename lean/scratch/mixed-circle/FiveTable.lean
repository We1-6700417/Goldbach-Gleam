import WheelInterval
import Mathlib.Data.Nat.Factors

namespace MixedCircle.Wheel.Five

def small : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

def tail : List ℕ :=
  (List.range 1233).filter fun p => decide (98 ≤ p ∧ p.Coprime small.prod)

def cost : List ℕ → ℕ
  | [] => 0
  | p :: ps => 1000000 / p + 1 + cost ps

theorem small_ok : ∀ p ∈ small, 2 ≤ p ∧ p < 98 := by decide +kernel

theorem small_coprime : small.Pairwise Nat.Coprime := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem small_cover : ∀ p : Fin 98, p.val.Prime → p.val ∈ small := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem table_cost : cost tail ≤ 426000 ∧ tail.length ≤ 177 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem density_check : (9574000000000000 : ℚ) ≤ 500000000000000000 * density 2 small := by
  decide +kernel

theorem tail_spec {p : ℕ} : p ∈ tail ↔ p < 1233 ∧ 98 ≤ p ∧ p.Coprime small.prod := by
  simp only [tail, List.mem_filter, List.mem_range, decide_eq_true_eq]

theorem cover {p : ℕ} (hp : p.Prime) (h : p < 1233) : p ∈ tail ++ small := by
  rw [List.mem_append]
  by_cases he : p < 98
  · exact .inr (small_cover ⟨p,he⟩ hp)
  · have hh : ∀ q ∈ small, p.Coprime q := by
      intro q hq
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      obtain ⟨h2,hq'⟩ := small_ok q hq
      have := Nat.le_of_dvd (by omega : 0 < q) hd
      omega
    exact .inl (tail_spec.mpr ⟨h, le_of_not_gt he, Nat.coprime_list_prod_right_iff.mpr hh⟩)

#print axioms density_check
#print axioms cover
#print axioms table_cost
end MixedCircle.Wheel.Five
