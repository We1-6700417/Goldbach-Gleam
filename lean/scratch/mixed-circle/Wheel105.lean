import WheelInterval

open Finset
namespace MixedCircle.Wheel

def odds105 : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103]

def candidates (n : ℕ) := (sift n I odds105).filter fun x => Nat.ModEq 2 x 1

private theorem odds_good : ∀ p ∈ odds105, 1 < p ∧ p ≤ 105 ∧ Nat.Coprime 2 p := by
  decide +kernel

private theorem odds_coprime : odds105.Pairwise Nat.Coprime := by decide +kernel

theorem candidates_bound (n : ℕ) :
    |((candidates n).card : ℚ) - 250000000000000000 * density n odds105| ≤
      2541865828329 := by
  have h := sift_progression (a := H/2) (b := H) (by unfold H; decide) n odds105
    (fun p hp => Nat.lt_trans (by decide) (odds_good p hp).1) odds_coprime 2 1
    (by decide) (fun p hp => (odds_good p hp).2.2)
  have eq : ((H : ℚ) - ↑(H / 2)) * density n odds105 / ↑(2 : ℕ) =
      250000000000000000 * density n odds105 := by
    generalize density n odds105 = x
    norm_num [H]
    ring
  rw [eq] at h
  exact h

private theorem mem_sift {n x : ℕ} {W : Finset ℕ} (hx : x ∈ W) (ps : List ℕ)
    (h : ∀ p ∈ ps, ¬Nat.ModEq p x 0 ∧ ¬Nat.ModEq p x n) : x ∈ sift n W ps := by
  induction ps with
  | nil => exact hx
  | cons p ps ih =>
    have hg := h p List.mem_cons_self
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ih (fun q hq => h q (List.mem_cons_of_mem p hq)),
      hg.1⟩, hg.2⟩

private theorem large_prime {x p : ℕ} (hx : x.Prime) (hx' : 105 < x)
    (hp : p ∈ odds105) : ¬ p ∣ x := by
  have hg := odds_good p hp
  intro hd
  rcases hx.eq_one_or_self_of_dvd p hd with e | e <;> omega

theorem pairs_subset {n : ℕ} (hn : n ∈ Icc L C) : pairs n ⊆ candidates n := by
  intro x hx
  obtain ⟨hx', hq⟩ := mem_filter.mp hx
  obtain ⟨hi, hp⟩ := mem_filter.mp hx'
  obtain ⟨hle, hj⟩ := reflection hn hi
  have ha : 105 < x := lt_trans (by unfold H; decide : 105 < H/2) (mem_Ioc.mp hi).1
  have hb : 105 < n-x := lt_of_lt_of_le (by unfold L H; decide : 105 < L-H) (mem_Icc.mp hj).1
  apply mem_filter.mpr
  constructor
  · apply mem_sift hi
    intro p hpp
    exact ⟨fun h => large_prime hp ha hpp (Nat.modEq_zero_iff_dvd.mp h),
      fun h => large_prime hq hb hpp ((Nat.modEq_iff_dvd' hle).mp h)⟩
  · change x % 2 = 1
    rcases hp.eq_two_or_odd with e | e <;> omega

#print axioms pairs_subset
#print axioms candidates_bound
end MixedCircle.Wheel
