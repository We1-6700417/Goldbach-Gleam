import ReflectedPrimeFloor

open Finset
namespace MixedCircle.Thirty
noncomputable section

theorem card_inter_lower {α : Type} [DecidableEq α]
    {U A B : Finset α} (hA : A ⊆ U) (hB : B ⊆ U) :
    A.card + B.card ≤ U.card + (A ∩ B).card := by
  have hu : (A ∪ B).card ≤ U.card := card_le_card (by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact hA h
    · exact hB h)
  have he := Finset.card_union_add_card_inter A B
  omega

theorem window_card : I.card = 500000000000000000 := by
  unfold MixedCircle.I
  rw [Nat.card_Ioc]
  unfold H
  norm_num

private theorem prime_inter_pair (n : ℕ) :
    (I.filter Nat.Prime) ∩ primeComplements n = pairs n := by
  ext p
  simp only [primeComplements, pairs, mem_inter, mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.1.1,h.2⟩⟩

theorem marginal_bridge {n : ℕ} (hn : n ∈ Icc L C) :
    9437000000000000 ≤ I.card + (pairs n).card := by
  have h := card_inter_lower
    (U := I) (A := I.filter Nat.Prime) (B := primeComplements n)
    (filter_subset _ _) (filter_subset _ _)
  rw [prime_inter_pair] at h
  have hP : 9237000000000000 ≤ (I.filter Nat.Prime).card := first_window_prime_floor
  have hQ : 200000000000000 ≤ (primeComplements n).card := prime_complement_floor hn
  have hw := window_card
  omega

theorem pair_lower_from_marginals {n : ℕ} (hn : n ∈ Icc L C) :
    (I.filter Nat.Prime).card + (primeComplements n).card - I.card ≤
      (pairs n).card := by
  have h := card_inter_lower
    (U := I) (A := I.filter Nat.Prime) (B := primeComplements n)
    (filter_subset _ _) (filter_subset _ _)
  rw [prime_inter_pair] at h
  omega

theorem pair_threshold_from_marginals {n : ℕ} (hn : n ∈ Icc L C)
    (hlarge : 500000000000000000 + 143920000000000 ≤
      (I.filter Nat.Prime).card + (primeComplements n).card) :
    143920000000000 ≤ (pairs n).card := by
  have h := pair_lower_from_marginals hn
  have hw := window_card
  omega

theorem disjoint_marginals {N a b : ℕ} (hab : a + b ≤ N) :
    ∃ A B : Finset ℕ,
      A ⊆ Finset.range N ∧ B ⊆ Finset.range N ∧
      a ≤ A.card ∧ b ≤ B.card ∧ Disjoint A B := by
  let A : Finset ℕ := Finset.range a
  let B : Finset ℕ := (Finset.range b).image (fun x => a + x)
  have hA : A ⊆ Finset.range N := by
    intro x hx
    simp only [A, Finset.mem_range] at hx ⊢
    omega
  have hB : B ⊆ Finset.range N := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_range] at hy ⊢
    omega
  have hcardA : A.card = a := by simp [A]
  have hcardB : B.card = b := by
    calc
      B.card = (Finset.range b).card := by
        unfold B
        exact Finset.card_image_of_injective _ (by intro x y hxy; dsimp at hxy; omega)
      _ = b := Finset.card_range b
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hxB
    simp only [A, Finset.mem_range] at hxA
    have hy' : y < b := Finset.mem_range.mp hy
    have hx' : x < a := by simpa [A] using hxA
    omega
  exact ⟨A, B, hA, hB, by omega, by omega, hd⟩

theorem marginal_parity_obstruction :
    9237000000000000 + 200000000000000 ≤ 500000000000000000 := by decide

theorem concrete_disjoint_marginals :
    ∃ A B : Finset ℕ,
      A ⊆ Finset.range 500000000000000000 ∧
      B ⊆ Finset.range 500000000000000000 ∧
      9237000000000000 ≤ A.card ∧
      200000000000000 ≤ B.card ∧
      Disjoint A B := by
  obtain ⟨A, B, hA, hB, ha, hb, hd⟩ :=
    disjoint_marginals (N := 500000000000000000)
      (a := 9237000000000000) (b := 200000000000000) (by decide)
  exact ⟨A, B, hA, hB, ha, hb, hd⟩

#print axioms card_inter_lower
#print axioms marginal_bridge
#print axioms disjoint_marginals
#print axioms marginal_parity_obstruction
#print axioms concrete_disjoint_marginals
end
end MixedCircle.Thirty
