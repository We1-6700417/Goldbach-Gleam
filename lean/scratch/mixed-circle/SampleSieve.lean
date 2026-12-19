import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

open Finset
namespace MixedCircle.Sample

def survivors (a k : ℕ) (ps : List ℕ) :=
  (Ioc a (a+k)).filter fun x => ∀ p ∈ ps, ¬p ∣ x

def bounds : List ℕ → ℕ → ℕ × ℕ
  | [], k => (k,k)
  | p::ps, k =>
    if k = 0 then (0,0) else
      let v := bounds ps k
      (v.1 - (bounds ps ((k+p-1)/p)).2, v.2 - (bounds ps (k/p)).1)

theorem count_mono {a m k : ℕ} (h : m ≤ k) (ps : List ℕ) :
    (survivors a m ps).card ≤ (survivors a k ps).card := by
  apply card_le_card
  intro x hx
  obtain ⟨hh,ho⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hh).1,
    (mem_Ioc.mp hh).2.trans (Nat.add_le_add_left h a)⟩,ho⟩

theorem divide_out (a k p : ℕ) (hp : 0 < p) (ps : List ℕ)
    (hco : ∀ q ∈ ps, Nat.Coprime p q) :
    (survivors a k (p::ps)).card =
    (survivors a k ps).card - (survivors (a/p) ((a+k)/p-a/p) ps).card := by
  let m := (a+k)/p-a/p
  have he : a/p + m = (a+k)/p :=
    Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right a k))
  have hm : (survivors a k ps).filter (fun x => p ∣ x) =
      (survivors (a/p) m ps).image (fun y => p*y) := by
    ext x
    simp only [survivors, mem_filter, mem_Ioc, mem_image, he]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩,hs⟩,y,rfl⟩
      exact ⟨y,⟨⟨(Nat.div_lt_iff_lt_mul hp).mpr (by rwa [Nat.mul_comm]),
        (Nat.le_div_iff_mul_le hp).mpr (by rwa [Nat.mul_comm])⟩,
        fun q hq h => hs q hq (dvd_mul_of_dvd_right h p)⟩,rfl⟩
    · rintro ⟨y,⟨⟨ha,hb⟩,hs⟩,rfl⟩
      rw [Nat.div_lt_iff_lt_mul hp] at ha
      rw [Nat.le_div_iff_mul_le hp] at hb
      rw [Nat.mul_comm y p] at ha hb
      exact ⟨⟨⟨ha,hb⟩, fun q hq h => hs q hq ((hco q hq).symm.dvd_of_dvd_mul_left h)⟩,
        dvd_mul_right _ _⟩
  have hf : (survivors a k ps).filter (fun x => ¬p ∣ x) = survivors a k (p::ps) := by
    ext
    simp [survivors, and_assoc, and_left_comm, and_comm]
  have hh := card_filter_add_card_filter_not (s := survivors a k ps) (fun x => p ∣ x)
  rw [hm,hf,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h)] at hh
  change _ = _ - (survivors (a/p) m ps).card
  omega

theorem interval (a k : ℕ) (ps : List ℕ)
    (hpos : ∀ q ∈ ps, 0 < q) (hco : ps.Pairwise Nat.Coprime) :
    (bounds ps k).1 ≤ (survivors a k ps).card ∧
    (survivors a k ps).card ≤ (bounds ps k).2 := by
  induction ps generalizing a k with
  | nil => simp [bounds,survivors]
  | cons p ps ih =>
    by_cases hk : k = 0
    · simp [hk,bounds,survivors]
    obtain ⟨hc,ht⟩ := List.pairwise_cons.mp hco
    have hp := hpos p List.mem_cons_self
    have ih' := fun b n => ih b n (fun q hq => hpos q (List.mem_cons_of_mem p hq)) ht
    have hh := ih' a k
    have hlo : k/p ≤ (a+k)/p - a/p := by
      have h : a/p+k/p ≤ (a+k)/p := Nat.div_add_div_le_add_div
      omega
    have hhi : (a+k)/p - a/p ≤ (k+p-1)/p := by
      have hu := (Nat.div_le_iff_le_mul_add_pred hp).mp (le_refl (a/p))
      have hv := Nat.div_mul_le_self (a+k) p
      rw [Nat.mul_comm p (a/p)] at hu
      rw [Nat.le_div_iff_mul_le hp,Nat.sub_mul,Nat.sub_le_iff_le_add]
      omega
    have h₁ := (ih' (a/p) (k/p)).1.trans (count_mono (a := a/p) hlo ps)
    have h₂ := (count_mono (a := a/p) hhi ps).trans (ih' (a/p) ((k+p-1)/p)).2
    rw [divide_out a k p hp ps hc,bounds,ite_eq_right hk]
    dsimp only
    omega

def small : List ℕ :=
  [103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem sieve_value : (bounds small 30030).2 = 4315 := by decide +kernel

theorem sample_primes (a : ℕ) (ha : 103 ≤ a) :
    ((Ioc a (a+30030)).filter Nat.Prime).card ≤ 4315 := by
  have hs : ∀ p ∈ small, 1 < p ∧ p ≤ 103 := by decide +kernel
  have hb := (interval a 30030 small
    (fun p hp => Nat.lt_trans (by decide) (hs p hp).1) (by decide +kernel)).2
  rw [sieve_value] at hb
  refine le_trans (card_le_card ?_) hb
  intro x hx
  obtain ⟨hi,hp⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hi,fun p hq hd => ?_⟩
  have hl := (mem_Ioc.mp hi).1
  have hlim := hs p hq
  rcases hp.eq_one_or_self_of_dvd p hd with he | he <;> omega

#print axioms sample_primes
end MixedCircle.Sample
