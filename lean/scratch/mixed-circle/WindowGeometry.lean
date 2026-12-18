import MixedOrthogonality

open MeasureTheory
namespace MixedCircle
noncomputable section

theorem window_reflection_eq {n : ℕ} (hn : n ∈ Finset.Icc L C) :
    I.filter (fun p => n - p ∈ J) = I := by
  apply Finset.filter_eq_self.mpr
  intro p hp
  exact (reflection hn hp).2

theorem window_length : I.card = H / 2 := by
  rw [show I = Finset.Icc (H / 2 + 1) H by
    ext p
    simp only [I, Finset.mem_Ioc, Finset.mem_Icc]
    omega]
  rw [Nat.card_Icc]
  norm_num [H]

theorem window_length_numeric : I.card = 500000000000000000 := by
  rw [window_length]
  norm_num [H]

end
end MixedCircle
