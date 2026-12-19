import Mathlib.Data.Int.CardIntervalMod
import MixedOrthogonality

/- Sift both entries of a reflected pair in one interval. Each extra
   coprime modulus costs at most a factor three in the endpoint error. -/
open Finset
namespace MixedCircle.Wheel

def res (W : Finset ℕ) (d a : ℕ) : ℚ :=
  (W.filter fun x => Nat.ModEq d x a).card

def avoid (W : Finset ℕ) (p z : ℕ) : Finset ℕ :=
  W.filter fun x => ¬Nat.ModEq p x z

def sift (n : ℕ) (W : Finset ℕ) : List ℕ → Finset ℕ
  | [] => W
  | p :: ps => avoid (avoid (sift n W ps) p 0) p n

def density (n : ℕ) : List ℕ → ℚ
  | [] => 1
  | p :: ps => density n ps * (1 - (if p ∣ n then 1 else 2 : ℚ) / p)

theorem res_interval {a b d : ℕ} (hab : a ≤ b) (hd : 0 < d) (z : ℕ) :
    |res (Ioc a b) d z - ((b : ℚ) - a)/d| ≤ 1 := by
  let u := ((a : ℚ) - z) / d
  let v := ((b : ℚ) - z) / d
  have huv : u ≤ v := div_le_div_of_nonneg_right
    (sub_le_sub (Nat.cast_le.mpr hab) le_rfl) (by positivity)
  have he := Nat.Ioc_filter_modEq_card a b hd z
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono huv))] at he
  have he' : res (Ioc a b) d z = (⌊v⌋ : ℚ) - ⌊u⌋ := by
    unfold res
    have hz := congrArg (fun k : ℤ => (k : ℚ)) he
    simpa only [Int.cast_natCast, Int.cast_sub] using hz
  rw [he', show ((b : ℚ)-a)/d = v-u by unfold v u; ring]
  exact abs_le.mpr (by
    constructor <;> linarith [Int.floor_le u, Int.floor_le v,
      Int.lt_floor_add_one u, Int.lt_floor_add_one v])

theorem remove_res (W : Finset ℕ) {d p : ℕ} (co : d.Coprime p) (a z : ℕ) :
    res (avoid W p z) d a = res W d a -
      res W (d*p) (Nat.chineseRemainder co a z).val := by
  let c := Nat.chineseRemainder co a z
  have hi : (W.filter fun x => Nat.ModEq d x a).filter (fun x => Nat.ModEq p x z) =
      W.filter (fun x => Nat.ModEq (d*p) x c.val) := by
    rw [filter_filter]
    refine filter_congr fun x _ => ⟨fun h => Nat.chineseRemainder_modEq_unique co h.1 h.2,
      fun h => ?_⟩
    obtain ⟨h₁,h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul co).mpr h
    exact ⟨h₁.trans c.prop.1, h₂.trans c.prop.2⟩
  have hother : (W.filter fun x => Nat.ModEq d x a).filter (fun x => ¬ Nat.ModEq p x z) =
      (avoid W p z).filter (fun x => Nat.ModEq d x a) := by
    simp only [avoid, filter_filter, and_comm]
  have hc := card_filter_add_card_filter_not (s := W.filter fun x => Nat.ModEq d x a)
    (fun x => Nat.ModEq p x z)
  rw [hi, hother] at hc
  apply eq_sub_iff_add_eq.mpr
  unfold res
  rw [add_comm]
  exact_mod_cast hc

theorem remove_both (W : Finset ℕ) {d p : ℕ} (co : d.Coprime p) (a n : ℕ) :
    res (avoid (avoid W p 0) p n) d a = res W d a -
      res W (d*p) (Nat.chineseRemainder co a 0).val -
      (if p ∣ n then 0 else res W (d*p) (Nat.chineseRemainder co a n).val) := by
  rw [remove_res _ co, remove_res _ co]
  by_cases h : p ∣ n
  · rw [ite_eq_left h]
    have hz : (avoid W p 0).filter
        (fun x => Nat.ModEq (d*p) x (Nat.chineseRemainder co a n).val) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx', he⟩ := mem_filter.mp hx
      have hm := (Nat.modEq_and_modEq_iff_modEq_mul co).mpr he
      exact (mem_filter.mp hx').2 ((hm.2.trans (Nat.chineseRemainder co a n).prop.2).trans
        (Nat.modEq_zero_iff_dvd.mpr h))
    simp only [res, hz, card_empty, Nat.cast_zero]
  · rw [ite_eq_right h]
    congr 1
    unfold res
    have heq : (avoid W p 0).filter
        (fun x => Nat.ModEq (d*p) x (Nat.chineseRemainder co a n).val) =
        W.filter (fun x => Nat.ModEq (d*p) x (Nat.chineseRemainder co a n).val) := by
      rw [avoid, filter_filter]
      refine filter_congr fun x _ => and_iff_right_of_imp (fun hx hzero => ?_)
      have hm := (Nat.modEq_and_modEq_iff_modEq_mul co).mpr hx
      exact h (Nat.modEq_zero_iff_dvd.mp
        ((hm.2.trans (Nat.chineseRemainder co a n).prop.2).symm.trans hzero))
    rw [heq]

theorem sift_progression {a b : ℕ} (hab : a ≤ b) (n : ℕ)
    (ps : List ℕ) (hp : ∀ p ∈ ps, 0 < p) (hc : ps.Pairwise Nat.Coprime)
    (d z : ℕ) (hd : 0 < d) (hco : ∀ p ∈ ps, d.Coprime p) :
    |res (sift n (Ioc a b) ps) d z - ((b : ℚ)-a) * density n ps / d| ≤
      3 ^ ps.length := by
  induction ps generalizing d z with
  | nil => simpa only [sift, density, mul_one, List.length_nil, pow_zero] using res_interval hab hd z
  | cons p ps ih =>
    obtain ⟨hcop,hcs⟩ := List.pairwise_cons.mp hc
    have hp0 := hp p List.mem_cons_self
    have cop := hco p List.mem_cons_self
    have hs : ∀ q ∈ ps, 0 < q := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have hd' : ∀ q ∈ ps, d.Coprime q := fun q hq => hco q (List.mem_cons_of_mem p hq)
    have hu := ih hs hcs d z hd hd'
    have hv := ih hs hcs (d*p) (Nat.chineseRemainder cop z 0).val (Nat.mul_pos hd hp0)
      (fun q hq => (hd' q hq).mul_left (hcop q hq))
    have hw := ih hs hcs (d*p) (Nat.chineseRemainder cop z n).val (Nat.mul_pos hd hp0)
      (fun q hq => (hd' q hq).mul_left (hcop q hq))
    rw [sift, remove_both _ cop, density, List.length_cons, pow_succ]
    have eqn (r : ℚ) :
        ((b : ℚ)-a)*(density n ps * (1 - r/p))/d =
        ((b : ℚ)-a)*density n ps/d - r*(((b : ℚ)-a)*density n ps/((d*p : ℕ) : ℚ)) := by
      push_cast
      ring
    rw [eqn]
    have hpos : (0 : ℚ) ≤ 3^ps.length := by positivity
    rw [abs_le] at hu hv hw ⊢
    split <;> constructor <;> linarith

end MixedCircle.Wheel
