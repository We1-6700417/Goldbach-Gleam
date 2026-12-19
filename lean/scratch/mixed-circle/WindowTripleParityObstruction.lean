import FourWindowFinal
import IntersectionObstruction

open Finset
namespace MixedCircle

/-- A three-way finite model of the parity obstruction.  Even after retaining
    the known first-window prime floor, the reflected-prime floor, and the
    four-factor sieve floor, the three sets can be pairwise disjoint.  Thus
    these marginal lower bounds alone cannot force a genuine prime pair. -/
theorem window_triple_marginals_allow_empty_intersection :
    ∃ U P Q R : Finset ℕ,
      U.card = 500000000000000000 ∧
      P ⊆ U ∧ Q ⊆ U ∧ R ⊆ U ∧
      9237000000000000 ≤ P.card ∧
      200000000000000 ≤ Q.card ∧
      1221000000000000 ≤ R.card ∧
      (P ∩ Q ∩ R).card = 0 := by
  let a : ℕ := 9237000000000000
  let b : ℕ := 200000000000000
  let c : ℕ := 1221000000000000
  let N : ℕ := 500000000000000000
  have habc : a + b + c ≤ N := by
    dsimp [a,b,c,N]
    omega
  let P : Finset ℕ := Finset.range a
  let Q : Finset ℕ := (Finset.range b).image (fun x => a + x)
  let R : Finset ℕ := (Finset.range c).image (fun x => a + b + x)
  let U : Finset ℕ := Finset.range N
  have hP : P ⊆ U := by
    intro x hx
    simp only [P, U, mem_range] at hx ⊢
    omega
  have hQ : Q ⊆ U := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simp only [U, mem_range] at hy ⊢
    dsimp [a,b,c,N] at habc ⊢
    omega
  have hR : R ⊆ U := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simp only [U, mem_range] at hy ⊢
    dsimp [a,b,c,N] at habc ⊢
    omega
  have hPc : P.card = a := by simp [P]
  have hQc : Q.card = b := by
    unfold Q
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      dsimp at hxy
      omega
  have hRc : R.card = c := by
    unfold R
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      dsimp at hxy
      omega
  have hdPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hxQ
    simp only [P, mem_range] at hxP
    have hy' : y < b := Finset.mem_range.mp hy
    dsimp [a] at hxy ⊢
    omega
  have hdPR : Disjoint P R := by
    rw [Finset.disjoint_left]
    intro x hxP hxR
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hxR
    simp only [P, mem_range] at hxP
    have hy' : y < c := Finset.mem_range.mp hy
    dsimp [a,b] at hxy ⊢
    omega
  have hdQR : Disjoint Q R := by
    rw [Finset.disjoint_left]
    intro x hxQ hxR
    obtain ⟨u, hu, hxu⟩ := Finset.mem_image.mp hxQ
    obtain ⟨v, hv, hxv⟩ := Finset.mem_image.mp hxR
    have hu' : u < b := Finset.mem_range.mp hu
    have hv' : v < c := Finset.mem_range.mp hv
    dsimp [a,b] at hxu hxv
    omega
  refine ⟨U,P,Q,R, by simp [U,N], hP,hQ,hR, ?_, ?_, ?_, ?_⟩
  · simpa [hPc, a]
  · simpa [hQc, b]
  · simpa [hRc, c]
  · rw [Finset.card_eq_zero.mpr]
    exact Finset.eq_empty_iff_forall_notMem.mpr (by
      intro x hx
      obtain ⟨hxPQ, hxR⟩ := Finset.mem_inter.mp hx
      obtain ⟨hxP, hxQ⟩ := Finset.mem_inter.mp hxPQ
      exact (Finset.disjoint_left.mp hdPQ) hxP hxQ)

/-- The preceding finite model is enough to refute the implication from the
    three marginal lower bounds to a positive prime-pair intersection. -/
theorem window_triple_marginals_do_not_imply_pair_floor :
    ∃ U P Q R : Finset ℕ,
      U.card = 500000000000000000 ∧
      P ⊆ U ∧ Q ⊆ U ∧ R ⊆ U ∧
      9237000000000000 ≤ P.card ∧
      200000000000000 ≤ Q.card ∧
      1221000000000000 ≤ R.card ∧
      ¬ (0 < (P ∩ Q ∩ R).card) := by
  obtain ⟨U,P,Q,R,hU,hP,hQ,hR,hPc,hQc,hRc,hzero⟩ :=
    window_triple_marginals_allow_empty_intersection
  exact ⟨U,P,Q,R,hU,hP,hQ,hR,hPc,hQc,hRc,by simpa [hzero]⟩

#print axioms window_triple_marginals_allow_empty_intersection
#print axioms window_triple_marginals_do_not_imply_pair_floor
end MixedCircle
