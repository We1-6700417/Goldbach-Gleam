import FourWindowCut
import FourWindowTail

open Finset
namespace MixedCircle.Wheel.FourWindow

attribute [local irreducible] tail mid

def initial (n : ℕ) := (sift n I small).filter fun x => Nat.ModEq 2 x 1
def core (n : ℕ) := cut n (initial n) mid
def kept (n : ℕ) := strike (strike (core n) 0 (tail 4000)) n (tail 5120)
def main (n : ℕ) : ℚ := 250000000000000000 * density n small

private theorem dens_le {m n : ℕ} (hm : m ∣ n) (ps : List ℕ)
    (hp : ∀ p ∈ ps, 3 ≤ p) :
    0 ≤ density m ps ∧ density m ps ≤ density n ps := by
  induction ps with
  | nil => simp [density]
  | cons p ps ih =>
    obtain ⟨ha,hb⟩ := ih (fun q hq => hp q (List.mem_cons_of_mem p hq))
    have h3 : (3:ℚ) ≤ p := by exact_mod_cast hp p List.mem_cons_self
    let v (a : ℕ) := (if p ∣ a then 1 else 2 : ℚ)
    have hv : v n ≤ v m := by
      unfold v
      by_cases hd : p ∣ m
      · simp only [hd,dvd_trans hd hm,ite_true,le_refl]
      · rw [ite_eq_right hd]
        split <;> norm_num
    have hle : v m ≤ p := by unfold v; split <;> linarith
    have hpos : 0 < (p:ℚ) := by linarith
    have hma : 0 ≤ 1-v m/p := sub_nonneg.mpr ((div_le_one hpos).mpr hle)
    rw [density,density]
    exact ⟨mul_nonneg ha hma, mul_le_mul hb (sub_le_sub_left
      (div_le_div_of_nonneg_right hv hpos.le) _) hma (ha.trans hb)⟩

theorem main_lower {n : ℕ} (he : Even n) :
    12751000000000000 ≤ main n ∧ (3 ∣ n → 25502000000000000 ≤ main n) := by
  have hd := even_iff_two_dvd.mp he
  exact ⟨base_value.1.trans (mul_le_mul_of_nonneg_left
    (dens_le hd small small_ge).2 (by norm_num)), fun h =>
    base_value.2.trans (mul_le_mul_of_nonneg_left
      (dens_le (show 6 ∣ n by omega) small small_ge).2 (by norm_num))⟩

theorem initial_bound (n d z : ℕ) (hd : 0 < d)
    (hc : ∀ p ∈ base, d.Coprime p) :
    |res (initial n) d z - main n/d| ≤ 4782969 := by
  have hpair : (2 :: small).Pairwise Nat.Coprime :=
    (List.pairwise_append.mp cop).2.1
  obtain ⟨h2,hs⟩ := List.pairwise_cons.mp hpair
  have hd2 := hc 2 List.mem_cons_self
  let c := Nat.chineseRemainder hd2 z 1
  have hr : res (initial n) d z = res (sift n I small) (d*2) c.val := by
    unfold res initial
    rw [filter_filter]
    apply congrArg (fun V : Finset ℕ => (V.card:ℚ))
    refine filter_congr fun x _ => ⟨fun h => Nat.chineseRemainder_modEq_unique hd2 h.2 h.1,
      fun h => ?_⟩
    obtain ⟨ha,hb⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hd2).mpr h
    exact ⟨hb.trans c.prop.2,ha.trans c.prop.1⟩
  have hh := sift_progression (a := H/2) (b := H) (by unfold H; decide) n small
    (fun p hp => Nat.lt_of_lt_of_le (by decide) (small_ge p hp)) hs (d*2) c.val
    (Nat.mul_pos hd (by decide))
    (fun p hp => (hc p (List.mem_cons_of_mem 2 hp)).mul_left (h2 p hp))
  rw [show (H:ℚ) - ↑(H/2) = 500000000000000000 by norm_num [H],
    Nat.cast_mul,Nat.cast_ofNat] at hh
  rw [hr,show main n/d = 500000000000000000 * density n small / ((d:ℚ)*2) by
    unfold main; ring]
  exact hh

theorem core_bounds {n : ℕ} (he : Even n) :
    3723264 * main n/10000000 - 1090025*4782969 ≤ ((core n).card : ℚ) ∧
    ∀ k p : ℕ, p ∈ tail k → ∀ z : ℕ,
      res (core n) p z ≤ (4958424 * main n/10000000) *
        (1000000 / p + 1 : ℕ) / 1000000 + 17673*4782969 := by
  have hB : 0 ≤ main n := (by norm_num : (0:ℚ) ≤ 12751000000000000).trans (main_lower he).1
  have hv := cut_valid n (initial n) hB (initial_bound n) mid mid_ge cop
  constructor
  · have h := (hv 1 0 (by decide) (fun _ _ => Nat.coprime_one_left _)).three
    have hh : res (core n) 1 0 = (core n).card := by
      unfold res
      rw [filter_true_of_mem (fun _ _ => Nat.modEq_one)]
    change -res (core n) 1 0 ≤ (grid mid).three.val (main n/↑(1:ℕ)) 4782969 at h
    rw [grid_value.2,hh] at h
    norm_num only [Cap.val, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat,
      Nat.cast_one,div_one] at h
    linarith only [h]
  · intro k p hp z
    obtain ⟨_,h600,hb,hm⟩ := tail_spec.mp hp
    have hpos : 0 < p := by omega
    have hc : ∀ q ∈ moduli, p.Coprime q := by
      intro q hq
      exact (List.mem_append.mp hq).elim
        (Nat.coprime_list_prod_right_iff.mp hm q) (Nat.coprime_list_prod_right_iff.mp hb q)
    have h := (hv p z hpos hc).two
    rw [grid_value.1] at h
    refine le_trans h ?_
    have hi : (1000000:ℚ) ≤ (p:ℚ) * ↑(1000000 / p + 1 : ℕ) := by
      exact_mod_cast (Nat.lt_mul_div_succ 1000000 hpos).le
    have hm' : main n/p ≤ main n * ↑(1000000 / p + 1 : ℕ)/1000000 := by
      apply (div_le_div_iff₀ (Nat.cast_pos.mpr hpos) (by norm_num : (0:ℚ)<1000000)).mpr
      linarith only [mul_le_mul_of_nonneg_left hi hB]
    norm_num only [Cap.val, Int.cast_ofNat,Nat.cast_ofNat]
    linarith only [hm']

private theorem numeric (B v w : ℚ)
    (hs : 3723264 * B/10000000 - 1090025*4782969 ≤ v)
    (hu : v ≤ w + (4958424*B/10000000)*543354/1000000 + 17673*4782969*1017) :
    (12751000000000000 ≤ B → 1221000000000000 ≤ w) ∧
    (25502000000000000 ≤ B → 2500000000000000 ≤ w) := by
  constructor <;> intro h <;> linarith only [hs,hu,h]

theorem kept_count {n : ℕ} (he : Even n) :
    1221000000000000 ≤ (kept n).card ∧
    (3 ∣ n → 2500000000000000 ≤ (kept n).card) := by
  obtain ⟨hs,hb⟩ := core_bounds he
  let A := 4958424 * main n/10000000
  have h₁ := strike_bound (Subset.refl (core n)) 0 (tail 4000) A (17673*4782969)
    (fun p hp => hb _ p hp 0)
  have sub : strike (core n) 0 (tail 4000) ⊆ core n :=
    fun x hx => (@strike_spec (core n) 0 x (tail 4000) hx).1
  have h₂ := strike_bound sub n (tail 5120) A (17673*4782969)
    (fun p hp => hb _ p hp n)
  have hc : (cost (tail 4000):ℚ) + cost (tail 5120) ≤ 543354 := by
    exact_mod_cast tail_value.1
  have hl : ((tail 4000).length:ℚ) + (tail 5120).length ≤ 1017 := by
    exact_mod_cast tail_value.2
  have hab : 0 ≤ main n := (by norm_num : (0:ℚ) ≤ 12751000000000000).trans (main_lower he).1
  have hA : 0 ≤ A := by unfold A; positivity
  have hu : ((core n).card:ℚ) ≤ (kept n).card + A * 543354/1000000 + 17673*4782969*1017 := by
    unfold kept
    linarith only [h₁,h₂,hl,mul_le_mul_of_nonneg_left hc hA]
  have h := numeric _ _ _ hs hu
  constructor
  · exact_mod_cast h.1 (main_lower he).1
  · intro hd
    exact_mod_cast h.2 ((main_lower he).2 hd)

#print axioms kept_count
end MixedCircle.Wheel.FourWindow
