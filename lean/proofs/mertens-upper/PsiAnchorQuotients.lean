import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat

namespace MertensPsiFactorial

open Finset

private theorem reciprocal_quotient {N d : ℕ} (hd : 0 < d) (h : d ≤ N / d) :
    N / (N / d) = d := by
  have hQ : 0 < N / d := hd.trans_le h
  have hRem := (Nat.mod_lt N hd).trans_le h
  have hDiv := Nat.div_add_mod N d
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hQ).2
    change N < (d + 1) * (N / d)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · apply (Nat.le_div_iff_mul_le hQ).2
    omega

/-- Enumerate the distinct quotients using two disjoint ranges of length at
most `sqrt N`. This avoids constructing a finset with `N` entries. -/
theorem sum_distinct_quotients {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → R) :
    (∑ q ∈ (Ioc 0 N).image (fun d => N / d), f q) =
      (∑ q ∈ Ioc 0 N.sqrt, f q) + ∑ d ∈ Ioc 0 (N / (N.sqrt + 1)), f (N / d) := by
  let s := N.sqrt
  let k := N / (s + 1)
  have hk : k ≤ s := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos s)).2
    (Nat.lt_succ_sqrt N))
  have h_large {d : ℕ} (hd : 0 < d) (hdk : d ≤ k) : s + 1 ≤ N / d := by
    apply (Nat.le_div_iff_mul_le hd).2
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos s)).1 hdk
  have hset : (Ioc 0 N).image (fun d => N / d) =
      Ioc 0 s ∪ (Ioc 0 k).image (fun d => N / d) := by
    ext q
    simp only [mem_image, mem_Ioc, mem_union]
    constructor
    · rintro ⟨d, ⟨hd, hdN⟩, rfl⟩
      by_cases hq : N / d ≤ s
      · exact Or.inl ⟨Nat.div_pos hdN hd, hq⟩
      · have h := (Nat.le_div_iff_mul_le hd).1 (show s + 1 ≤ N / d by omega)
        rw [Nat.mul_comm] at h
        exact Or.inr ⟨d, ⟨hd, (Nat.le_div_iff_mul_le (Nat.succ_pos s)).2 h⟩, rfl⟩
    · rintro (⟨hq, hqs⟩ | ⟨d, ⟨hd, hdk⟩, rfl⟩)
      · have hq' := (Nat.le_div_iff_mul_le hq).2 (Nat.le_sqrt.1 hqs)
        exact ⟨N / q, ⟨hq.trans_le hq', Nat.div_le_self ..⟩, reciprocal_quotient hq hq'⟩
      · exact ⟨d, ⟨hd, hdk.trans (Nat.div_le_self ..)⟩, rfl⟩
  have hdisj : Disjoint (Ioc 0 s) ((Ioc 0 k).image (fun d => N / d)) := by
    apply disjoint_left.2
    intro q hq hImage
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hImage
    have h := h_large (mem_Ioc.1 hd).1 (mem_Ioc.1 hd).2
    have hqs := (mem_Ioc.1 hq).2
    omega
  have hInj : Set.InjOn (fun d => N / d) (Ioc 0 k : Finset ℕ) := by
    intro a ha b hb hab
    change N / a = N / b at hab
    have hwa := mem_Ioc.mp (mem_coe.mp ha)
    have hwb := mem_Ioc.mp (mem_coe.mp hb)
    have ha' := reciprocal_quotient hwa.1 (hwa.2.trans (hk.trans (Nat.le_of_succ_le (h_large hwa.1 hwa.2))))
    have hb' := reciprocal_quotient hwb.1 (hwb.2.trans (hk.trans (Nat.le_of_succ_le (h_large hwb.1 hwb.2))))
    rw [← ha', hab, hb']
  rw [hset, sum_union hdisj, sum_image hInj]

end MertensPsiFactorial
