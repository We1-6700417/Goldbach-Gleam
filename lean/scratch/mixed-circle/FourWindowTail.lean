import FourWindowTable
open Finset
namespace MixedCircle.Wheel.FourWindow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem tail_value :
    cost (tail 4000) + cost (tail 5120) ≤ 543354 ∧
    (tail 4000).length + (tail 5120).length ≤ 1017 := by
  decide +kernel

def strike (W : Finset ℕ) (z : ℕ) : List ℕ → Finset ℕ
  | [] => W
  | p::ps => avoid (strike W z ps) p z

theorem strike_spec {W : Finset ℕ} {z x : ℕ} {ps : List ℕ}
    (hx : x ∈ strike W z ps) : x ∈ W ∧ ∀ p ∈ ps, ¬Nat.ModEq p x z := by
  induction ps with
  | nil => exact ⟨hx,by simp⟩
  | cons p ps ih =>
    obtain ⟨ho,hp⟩ := mem_filter.mp hx
    obtain ⟨hw,ht⟩ := ih ho
    exact ⟨hw,by simpa only [List.forall_mem_cons] using And.intro hp ht⟩

theorem strike_bound {W V : Finset ℕ} (hs : V ⊆ W) (z : ℕ) (ps : List ℕ)
    (B E : ℚ)
    (hu : ∀ p ∈ ps, res W p z ≤ B * (1000000 / p + 1 : ℕ) / 1000000 + E) :
    (V.card : ℚ) ≤ (strike V z ps).card + B * (cost ps) / 1000000 + E * ps.length := by
  induction ps with
  | nil => simp [strike,cost]
  | cons p ps ih =>
    have h := ih fun q hq => hu q (List.mem_cons_of_mem p hq)
    have hp := hu p List.mem_cons_self
    have hh : strike V z ps ⊆ W := fun x hx => hs (strike_spec hx).1
    have hc := card_filter_add_card_filter_not (s := strike V z ps) (fun x => Nat.ModEq p x z)
    have ht := card_le_card (filter_subset_filter (fun x => Nat.ModEq p x z) hh)
    have hd : ((strike V z ps).card : ℚ) ≤ (avoid (strike V z ps) p z).card + res W p z := by
      unfold avoid res
      exact_mod_cast (show (strike V z ps).card ≤
        ((strike V z ps).filter fun x => ¬ Nat.ModEq p x z).card +
        (W.filter fun x => Nat.ModEq p x z).card by omega)
    rw [strike,cost,List.length_cons]
    push_cast at h hp ⊢
    linarith only [h,hp,hd]

#print axioms tail_value
#print axioms strike_bound
end MixedCircle.Wheel.FourWindow
