import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Apache-2.0 extract from Conjectures.Cuts.Taska94d632967570e9e5d4aeac8.lean. Local benchmark only. -/
namespace SieveImports

def brk {α : Sort u} (x : α) : α := x

noncomputable def repK (k : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun x _ => x)
    (fun _ ih x s =>
      let y := Nat.lor x (Nat.shiftLeft x s)
      brk (ih y (Nat.add s s))) k



def startPos (lo d : Nat) : Nat :=
  bif Nat.ble lo (Nat.mul d d) then Nat.div (Nat.sub (Nat.mul d d) lo) 2
  else Nat.mod (Nat.mul (Nat.mod (Nat.sub d (Nat.mod lo d)) d) (Nat.div (Nat.add d 1) 2)) d



noncomputable def patK (L d : Nat) : Nat :=
  Nat.land (repK (Nat.succ (Nat.log2 (Nat.div (Nat.sub L 1) d))) 1 d)
    (Nat.sub (Nat.shiftLeft 1 L) 1)



noncomputable def combK (lo L d : Nat) : Nat :=
  let j0 := startPos lo d
  Bool.rec 0 (Nat.shiftLeft (patK L d) j0) (Nat.blt j0 L)



noncomputable def powsUpK (fuel : Nat) :
    Nat → Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat))
    (fun _ _ _ _ E => E)
    (fun _ ih d q j top E =>
      Bool.rec E ((q, j) :: ih d (Nat.mul q d) (Nat.succ j) top E) (Nat.ble q top)) fuel



noncomputable def powsK (fuel : Nat) :
    Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat))
    (fun _ _ _ _ _ E => E)
    (fun _ ih d q j lo top E =>
      Bool.rec (powsUpK 64 d q j top E) (ih d (Nat.mul q d) (Nat.succ j) lo top E)
        (Nat.blt q lo)) fuel



noncomputable def sieveK (lo L hi top : Nat) (l : List Nat) :
    Nat → List (Nat × Nat) → Nat × List (Nat × Nat) :=
  List.rec (motive := fun _ => Nat → List (Nat × Nat) → Nat × List (Nat × Nat))
    (fun acc E => (acc, E))
    (fun d _ ih acc E =>
      Bool.rec (acc, E)
        (let acc' := Nat.lor acc (combK lo L d)
         let E' := powsK 64 d (Nat.mul d d) 2 lo top E
         Bool.rec (brk (ih acc' E')) (brk (ih 0 E')) (Nat.beq acc' 0))
        (Nat.ble (Nat.mul d d) hi)) l



noncomputable def swarK (L : Nat) (w : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun x _ => x)
    (fun _ ih x r =>
      let s := Nat.shiftLeft 1 r
      let M := repK (Nat.succ (Nat.log2 (Nat.shiftRight L (Nat.succ r))))
        (Nat.sub (Nat.shiftLeft 1 s) 1) (Nat.add s s)
      let x' := Nat.add (Nat.land x M) (Nat.land (Nat.shiftRight x s) M)
      Bool.rec (brk (ih x' (Nat.succ r))) (brk (ih 0 (Nat.succ r))) (Nat.beq x' 0)) w



theorem brk_eq {α : Sort*} (x : α) : brk x = x := rfl

theorem repK_zero (x s : ℕ) : repK 0 x s = x := rfl

theorem repK_succ (k x s : ℕ) : repK (k + 1) x s = repK k (x ||| (x <<< s)) (s + s) := rfl



theorem testBit_repK (k : ℕ) : ∀ x s i : ℕ,
    (repK k x s).testBit i = true ↔ ∃ t < 2 ^ k, s * t ≤ i ∧ x.testBit (i - s * t) = true := by
  induction k with
  | zero =>
    intro x s i
    simp only [repK_zero, pow_zero, Nat.lt_one_iff]
    constructor
    · intro h; exact ⟨0, rfl, by simp, by simpa using h⟩
    · rintro ⟨t, rfl, -, h⟩; simpa using h
  | succ k ih =>
    intro x s i
    rw [repK_succ, ih]
    constructor
    · rintro ⟨t, ht, hle, hb⟩
      have e1 : (s + s) * t = 2 * (s * t) := by ring
      rw [e1] at hle hb
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_iff] at hb
      rcases hb with hb | ⟨hs, hb⟩
      · refine ⟨2 * t, by rw [pow_succ]; omega, ?_, ?_⟩
        · rw [show s * (2 * t) = 2 * (s * t) by ring]; exact hle
        · rw [show s * (2 * t) = 2 * (s * t) by ring]; exact hb
      · refine ⟨2 * t + 1, by rw [pow_succ]; omega, ?_, ?_⟩
        · rw [show s * (2 * t + 1) = 2 * (s * t) + s by ring]; omega
        · rw [show s * (2 * t + 1) = 2 * (s * t) + s by ring,
            show i - (2 * (s * t) + s) = i - 2 * (s * t) - s by omega]; exact hb
    · rintro ⟨t, ht, hle, hb⟩
      rcases Nat.even_or_odd' t with ⟨u, rfl | rfl⟩
      · refine ⟨u, by rw [pow_succ] at ht; omega, ?_, ?_⟩
        · rw [show (s + s) * u = s * (2 * u) by ring]; exact hle
        · rw [Nat.testBit_or, show (s + s) * u = s * (2 * u) by ring, hb, Bool.true_or]
      · refine ⟨u, by rw [pow_succ] at ht; omega, ?_, ?_⟩
        · rw [show (s + s) * u = 2 * (s * u) by ring]
          rw [show s * (2 * u + 1) = 2 * (s * u) + s by ring] at hle; omega
        · rw [show s * (2 * u + 1) = 2 * (s * u) + s by ring] at hle hb
          rw [Nat.testBit_or, Nat.testBit_shiftLeft, show (s + s) * u = 2 * (s * u) by ring]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
          right
          refine ⟨by omega, ?_⟩
          rw [show i - 2 * (s * u) - s = i - (2 * (s * u) + s) by omega]; exact hb

theorem patK_testBit {L d i : ℕ} (hd : 0 < d) :
    (patK L d).testBit i = true ↔ i < L ∧ d ∣ i := by
  unfold patK
  change ((repK (Nat.log2 ((L - 1) / d) + 1) 1 d) &&& (1 <<< L - 1)).testBit i = true ↔ _
  rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
    decide_eq_true_iff, testBit_repK]
  constructor
  · rintro ⟨⟨t, -, hle, hbit⟩, hiL⟩
    rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_iff] at hbit
    exact ⟨hiL, ⟨t, by omega⟩⟩
  · rintro ⟨hiL, t, rfl⟩
    refine ⟨⟨t, ?_, le_rfl, ?_⟩, hiL⟩
    · have h1 : t ≤ (L - 1) / d := by
        rw [Nat.le_div_iff_mul_le hd, mul_comm]; omega
      exact lt_of_le_of_lt h1 Nat.lt_log2_self
    · rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_iff]; omega

theorem combK_testBit {lo L d i : ℕ} (hd : 0 < d) (hi : i < L) :
    (combK lo L d).testBit i = true ↔ startPos lo d ≤ i ∧ d ∣ i - startPos lo d := by
  unfold combK; dsimp only
  by_cases hjL : startPos lo d < L
  · rw [show Nat.blt (startPos lo d) L = true from by simpa using hjL]
    change ((patK L d) <<< (startPos lo d)).testBit i = true ↔ _
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, patK_testBit hd]
    constructor
    · rintro ⟨hle, -, hdvd⟩; exact ⟨hle, hdvd⟩
    · rintro ⟨hle, hdvd⟩; exact ⟨hle, by omega, hdvd⟩
  · rw [show Nat.blt (startPos lo d) L = false from by
      rw [Bool.eq_false_iff]; intro h'
      exact absurd (Nat.le_of_ble_eq_true h' : startPos lo d + 1 ≤ L) (by omega)]
    change (0 : ℕ).testBit i = true ↔ _
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_and]
    intro h; omega

theorem startPos_of_le {lo d : ℕ} (h : lo ≤ d * d) : startPos lo d = (d * d - lo) / 2 := by
  unfold startPos
  rw [show Nat.ble lo (Nat.mul d d) = true from Nat.ble_eq_true_of_le h]; rfl

theorem startPos_of_lt {lo d : ℕ} (h : d * d < lo) :
    startPos lo d = ((d - lo % d) % d * ((d + 1) / 2)) % d := by
  unfold startPos
  rw [show Nat.ble lo (Nat.mul d d) = false from by
    rw [Bool.eq_false_iff]; intro h'
    exact absurd (Nat.le_of_ble_eq_true h' : lo ≤ d * d) (by omega)]; rfl



theorem startPos_spec {lo d : ℕ} (hlo : lo % 2 = 1) (hd : d % 2 = 1) (i : ℕ) :
    (d ∣ lo + 2 * i ∧ d * d ≤ lo + 2 * i) ↔ (startPos lo d ≤ i ∧ d ∣ i - startPos lo d) := by
  have hd0 : 0 < d := by omega
  have hcop : Nat.Coprime d 2 := by
    rw [Nat.coprime_comm, Nat.coprime_two_left]; exact Nat.odd_iff.mpr hd

  have key : d ∣ lo + 2 * startPos lo d ∧
      (lo ≤ d * d → lo + 2 * startPos lo d = d * d) ∧
      (d * d < lo → startPos lo d < d) := by
    by_cases h : lo ≤ d * d
    · rw [startPos_of_le h]
      have hpar : (d * d - lo) % 2 = 0 := by
        have : (d * d) % 2 = 1 := by rw [Nat.mul_mod, hd]
        omega
      have e : lo + 2 * ((d * d - lo) / 2) = d * d := by omega
      exact ⟨by rw [e]; exact Dvd.intro d rfl, fun _ => e, fun h' => absurd h (by omega)⟩
    · rw [startPos_of_lt (by omega)]
      refine ⟨?_, fun h' => absurd h' h, fun _ => Nat.mod_lt _ hd0⟩
      rw [← ZMod.natCast_eq_zero_iff]
      have h2 : 2 * ((d + 1) / 2) = d + 1 := by omega
      have hr : lo % d ≤ d := (Nat.mod_lt _ hd0).le
      have hc : (2 : ZMod d) * (((d + 1) / 2 : ℕ) : ZMod d) = 1 := by
        have := congrArg (fun n : ℕ => (n : ZMod d)) h2
        push_cast at this; rw [this]; simp
      push_cast [ZMod.natCast_mod, Nat.cast_sub hr]
      rw [show (lo : ZMod d) + 2 * (((d : ZMod d) - (lo : ZMod d)) * (((d + 1) / 2 : ℕ) : ZMod d))
          = lo + ((d : ZMod d) - lo) * (2 * (((d + 1) / 2 : ℕ) : ZMod d)) by ring, hc]
      simp
  obtain ⟨hdiv, hcase1, hcase2⟩ := key
  set j0 := startPos lo d
  constructor
  · rintro ⟨hdi, hsq⟩
    by_cases h : lo ≤ d * d
    · have e := hcase1 h
      have hij : j0 ≤ i := by omega
      refine ⟨hij, ?_⟩
      have : d ∣ 2 * (i - j0) := by
        have e2 : lo + 2 * i = (lo + 2 * j0) + 2 * (i - j0) := by omega
        rw [e2] at hdi; exact (Nat.dvd_add_right hdiv).mp hdi
      exact hcop.dvd_of_dvd_mul_left this
    · have hj := hcase2 (by omega)
      by_cases hij : j0 ≤ i
      · refine ⟨hij, ?_⟩
        have : d ∣ 2 * (i - j0) := by
          have e2 : lo + 2 * i = (lo + 2 * j0) + 2 * (i - j0) := by omega
          rw [e2] at hdi; exact (Nat.dvd_add_right hdiv).mp hdi
        exact hcop.dvd_of_dvd_mul_left this
      · exfalso
        have : d ∣ 2 * (j0 - i) := by
          have e2 : lo + 2 * j0 = (lo + 2 * i) + 2 * (j0 - i) := by omega
          rw [e2] at hdiv; exact (Nat.dvd_add_right hdi).mp hdiv
        have h3 := hcop.dvd_of_dvd_mul_left this
        have := Nat.le_of_dvd (by omega) h3
        omega
  · rintro ⟨hij, t, ht⟩
    have e2 : lo + 2 * i = (lo + 2 * j0) + d * (2 * t) := by
      rw [show d * (2 * t) = 2 * (d * t) by ring, ← ht]; omega
    refine ⟨?_, ?_⟩
    · rw [e2]; exact dvd_add hdiv (Dvd.intro _ rfl)
    · by_cases h : lo ≤ d * d
      · have := hcase1 h; rw [e2, this]; exact Nat.le_add_right _ _
      · omega

theorem sieveK_nil (lo L hi top acc : ℕ) (E : List (ℕ × ℕ)) :
    sieveK lo L hi top [] acc E = (acc, E) := rfl

theorem sieveK_cons_stop {lo L hi top d acc : ℕ} {ds : List ℕ} {E : List (ℕ × ℕ)}
    (h : hi < d * d) : sieveK lo L hi top (d :: ds) acc E = (acc, E) := by
  show Bool.rec (motive := fun _ => ℕ × List (ℕ × ℕ)) _ _ (Nat.ble (Nat.mul d d) hi) = _
  rw [show Nat.ble (Nat.mul d d) hi = false from by
    rw [Bool.eq_false_iff]; intro h'
    exact absurd (Nat.le_of_ble_eq_true h' : d * d ≤ hi) (by omega)]

theorem sieveK_cons_go {lo L hi top d acc : ℕ} {ds : List ℕ} {E : List (ℕ × ℕ)}
    (h : d * d ≤ hi) : sieveK lo L hi top (d :: ds) acc E =
      sieveK lo L hi top ds (acc ||| combK lo L d) (powsK 64 d (d * d) 2 lo top E) := by
  show Bool.rec (motive := fun _ => ℕ × List (ℕ × ℕ)) _ _ (Nat.ble (Nat.mul d d) hi) = _
  rw [show Nat.ble (Nat.mul d d) hi = true from Nat.ble_eq_true_of_le h]
  show Bool.rec (motive := fun _ => ℕ × List (ℕ × ℕ))
    (brk (sieveK lo L hi top ds (acc ||| combK lo L d) _))
    (brk (sieveK lo L hi top ds 0 _)) (Nat.beq (acc ||| combK lo L d) 0) = _
  cases hb : Nat.beq (acc ||| combK lo L d) 0
  · rfl
  · have : acc ||| combK lo L d = 0 := Nat.eq_of_beq_eq_true hb
    show brk (sieveK lo L hi top ds 0 _) = _
    rw [brk_eq, this]; rfl



theorem sieveK_fst_testBit {lo L hi top : ℕ} : ∀ (l : List ℕ), l.Pairwise (· < ·) →
    ∀ (acc : ℕ) (E : List (ℕ × ℕ)) (i : ℕ),
    (sieveK lo L hi top l acc E).1.testBit i = true ↔
      acc.testBit i = true ∨ ∃ d ∈ l, d * d ≤ hi ∧ (combK lo L d).testBit i = true := by
  intro l
  induction l with
  | nil => intro _ acc E i; simp [sieveK_nil]
  | cons d ds ih =>
    intro hl acc E i
    rw [List.pairwise_cons] at hl
    by_cases h : d * d ≤ hi
    · rw [sieveK_cons_go h, ih hl.2, Nat.testBit_or, Bool.or_eq_true]
      constructor
      · rintro ((h1 | h1) | ⟨e, he, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨d, List.mem_cons_self, h, h1⟩
        · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, h2⟩
      · rintro (h1 | ⟨e, he, h2, h3⟩)
        · exact Or.inl (Or.inl h1)
        · rcases List.mem_cons.mp he with rfl | he
          · exact Or.inl (Or.inr h3)
          · exact Or.inr ⟨e, he, h2, h3⟩
    · rw [sieveK_cons_stop (by omega)]
      constructor
      · intro h1; exact Or.inl h1
      · rintro (h1 | ⟨e, he, h2, -⟩)
        · exact h1
        · exfalso
          rcases List.mem_cons.mp he with rfl | he
          · exact h h2
          · have := hl.1 e he
            exact h (le_trans (Nat.mul_le_mul this.le this.le) h2)



theorem not_prime_iff_crossed {l : List ℕ} {hi n : ℕ}
    (hodd : ∀ d ∈ l, d % 2 = 1 ∧ 3 ≤ d)
    (hcomp : ∀ p, p.Prime → p % 2 = 1 → p * p ≤ hi → p ∈ l)
    (hn : n % 2 = 1) (hn3 : 3 ≤ n) (hnhi : n ≤ hi) :
    ¬ n.Prime ↔ ∃ d ∈ l, d * d ≤ hi ∧ d ∣ n ∧ d * d ≤ n := by
  constructor
  · intro hnp
    have hmin := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hdvd := Nat.minFac_dvd n
    have hodd' : n.minFac % 2 = 1 := by
      rcases hmin.eq_two_or_odd with h2 | h2
      · rw [h2] at hdvd; omega
      · exact h2
    refine ⟨n.minFac, hcomp _ hmin hodd' (by nlinarith), by nlinarith, hdvd, by nlinarith⟩
  · rintro ⟨d, hd, -, hdn, hsq⟩ hp
    have h3 := (hodd d hd).2
    rcases hp.eq_one_or_self_of_dvd d hdn with h | h
    · omega
    · subst h; nlinarith



theorem sieve_testBit_iff_prime {lo L hi top : ℕ} {l : List ℕ} {E : List (ℕ × ℕ)}
    (hl : l.Pairwise (· < ·)) (hodd : ∀ d ∈ l, d % 2 = 1 ∧ 3 ≤ d)
    (hcomp : ∀ p, p.Prime → p % 2 = 1 → p * p ≤ hi → p ∈ l)
    (hlo : lo % 2 = 1) (hlo3 : 3 ≤ lo) {i : ℕ} (hiL : i < L) (hihi : lo + 2 * i ≤ hi) :
    (sieveK lo L hi top l 0 E).1.testBit i = false ↔ (lo + 2 * i).Prime := by
  rw [← Bool.not_eq_true, sieveK_fst_testBit l hl, Nat.zero_testBit]
  simp only [Bool.false_eq_true, false_or]
  rw [← not_iff_not, not_not, not_prime_iff_crossed hodd hcomp (by omega) (by omega) hihi]
  constructor
  · rintro ⟨d, hd, h1, h2⟩
    have hd' := hodd d hd
    exact ⟨d, hd, h1, (startPos_spec hlo hd'.1 i).mpr ((combK_testBit (by omega) hiL).mp h2)⟩
  · rintro ⟨d, hd, h1, h2, h3⟩
    have hd' := hodd d hd
    exact ⟨d, hd, h1, (combK_testBit (by omega) hiL).mpr ((startPos_spec hlo hd'.1 i).mp ⟨h2, h3⟩)⟩



theorem primeBits_testBit {lo L hi top : ℕ} {l : List ℕ} {E : List (ℕ × ℕ)}
    (hl : l.Pairwise (· < ·)) (hodd : ∀ d ∈ l, d % 2 = 1 ∧ 3 ≤ d)
    (hcomp : ∀ p, p.Prime → p % 2 = 1 → p * p ≤ hi → p ∈ l)
    (hlo : lo % 2 = 1) (hlo3 : 3 ≤ lo) (hLhi : ∀ i < L, lo + 2 * i ≤ hi) (i : ℕ) :
    (Nat.xor (2 ^ L - 1) (Nat.land (sieveK lo L hi top l 0 E).1 (2 ^ L - 1))).testBit i = true ↔
      i < L ∧ (lo + 2 * i).Prime := by
  change ((2 ^ L - 1) ^^^ ((sieveK lo L hi top l 0 E).1 &&& (2 ^ L - 1))).testBit i = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hiL : i < L
  · rw [← sieve_testBit_iff_prime (top := top) (E := E) hl hodd hcomp hlo hlo3 hiL (hLhi i hiL)]
    cases (sieveK lo L hi top l 0 E).1.testBit i <;> simp [hiL]
  · simp [hiL]



noncomputable def primeBitsOf (lo L hi top : ℕ) (l : List ℕ) (E : List (ℕ × ℕ)) : ℕ :=
  Nat.xor (2 ^ L - 1) (Nat.land (sieveK lo L hi top l 0 E).1 (2 ^ L - 1))

theorem primeBitsOf_testBit {lo L hi top : ℕ} {l : List ℕ} {E : List (ℕ × ℕ)}
    (hl : l.Pairwise (· < ·)) (hodd : ∀ d ∈ l, d % 2 = 1 ∧ 3 ≤ d)
    (hcomp : ∀ p, p.Prime → p % 2 = 1 → p * p ≤ hi → p ∈ l)
    (hlo : lo % 2 = 1) (hlo3 : 3 ≤ lo) (hLhi : ∀ i < L, lo + 2 * i ≤ hi) (i : ℕ) :
    (primeBitsOf lo L hi top l E).testBit i = true ↔ i < L ∧ (lo + 2 * i).Prime :=
  primeBits_testBit hl hodd hcomp hlo hlo3 hLhi i

def fld (t x k : ℕ) : ℕ := (x >>> (t * k)) % 2 ^ t



def cnt (x a n : ℕ) : ℕ := ∑ j ∈ Finset.range n, (x.testBit (a + j)).toNat

theorem cnt_add (x a n m : ℕ) : cnt x a (n + m) = cnt x a n + cnt x (a + n) m := by
  unfold cnt; rw [Finset.sum_range_add]; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_; rw [Nat.add_assoc]

theorem cnt_le (x a n : ℕ) : cnt x a n ≤ n := by
  unfold cnt
  calc ∑ j ∈ Finset.range n, (x.testBit (a + j)).toNat ≤ ∑ _j ∈ Finset.range n, 1 :=
        Finset.sum_le_sum fun j _ => Bool.toNat_le _
    _ = n := by simp

theorem fld_one (x k : ℕ) : fld 1 x k = cnt x k 1 := by
  unfold fld cnt
  rw [Finset.sum_range_one, add_zero, one_mul, Nat.testBit, pow_one]
  rcases Nat.mod_two_eq_zero_or_one (x >>> k) with h | h <;> simp [h, Nat.one_and_eq_mod_two]

theorem fld_shiftRight (t x k : ℕ) : fld t (x >>> t) k = fld t x (k + 1) := by
  unfold fld; rw [← Nat.shiftRight_add]; congr 2; ring

theorem testBit_fld (t x k j : ℕ) :
    (fld t x k).testBit j = (decide (j < t) && x.testBit (t * k + j)) := by
  unfold fld; rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]



theorem fld_add (t : ℕ) : ∀ k a b : ℕ, (∀ j ≤ k, fld t a j + fld t b j < 2 ^ t) →
    fld t (a + b) k = fld t a k + fld t b k := by
  intro k
  induction k with
  | zero =>
    intro a b h
    have h0 := h 0 le_rfl
    simp only [fld, mul_zero, Nat.shiftRight_zero] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ k ih =>
    intro a b h
    have h0 := h 0 (Nat.zero_le _)
    simp only [fld, mul_zero, Nat.shiftRight_zero] at h0
    have hsplit : (a + b) >>> t = (a >>> t) + (b >>> t) := by
      simp only [Nat.shiftRight_eq_div_pow]
      rw [Nat.add_div (by positivity), ite_eq_right (show ¬ 2 ^ t ≤ a % 2 ^ t + b % 2 ^ t by omega), add_zero]
    rw [← fld_shiftRight, hsplit, ih, fld_shiftRight, fld_shiftRight]
    intro j hj
    rw [fld_shiftRight, fld_shiftRight]
    exact h (j + 1) (by omega)



def HalfMask (s C M : ℕ) : Prop := ∀ i < C, M.testBit i = decide (i % (2 * s) < s)

theorem fld_land_mask {s C M x k : ℕ} (hM : HalfMask s C M) (hk : 2 * s * (k + 1) ≤ C) :
    fld (2 * s) (x &&& M) k = fld s x (2 * k) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_fld, testBit_fld, Nat.testBit_and]
  by_cases hj : j < s
  · have h2 : j < 2 * s := by omega
    rw [hM _ (by nlinarith)]
    have : (2 * s * k + j) % (2 * s) = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    simp [h2, hj, this, show s * (2 * k) = 2 * s * k by ring]
  · by_cases h2 : j < 2 * s
    · rw [hM _ (by nlinarith)]
      have : (2 * s * k + j) % (2 * s) = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
      simp [hj, this]
    · simp [h2, hj]

theorem fld_shift_land_mask {s C M x k : ℕ} (hM : HalfMask s C M) (hk : 2 * s * (k + 1) ≤ C) :
    fld (2 * s) ((x >>> s) &&& M) k = fld s x (2 * k + 1) := by
  rw [fld_land_mask hM hk]
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_fld, testBit_fld, Nat.testBit_shiftRight]
  congr 2; ring
theorem fld_swar_round {s C M x k : ℕ} (hM : HalfMask s C M) (hk : 2 * s * (k + 1) ≤ C)
    (hsmall : ∀ j ≤ k, fld s x (2 * j) + fld s x (2 * j + 1) < 2 ^ (2 * s)) :
    fld (2 * s) ((x &&& M) + ((x >>> s) &&& M)) k = fld s x (2 * k) + fld s x (2 * k + 1) := by
  rw [fld_add, fld_land_mask hM hk, fld_shift_land_mask hM hk]
  intro j hj
  have hj' : 2 * s * (j + 1) ≤ C := le_trans (Nat.mul_le_mul_left _ (by omega)) hk
  rw [fld_land_mask hM hj', fld_shift_land_mask hM hj']
  exact hsmall j hj



theorem halfMask_repK (K s : ℕ) (hs : 0 < s) :
    HalfMask s (2 * s * 2 ^ K) (repK K (2 ^ s - 1) (s + s)) := by
  intro i hi
  have h2s : 0 < 2 * s := by omega
  rw [Bool.eq_iff_iff, testBit_repK, decide_eq_true_iff]
  constructor
  · rintro ⟨t, ht, hle, hb⟩
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff] at hb
    have e : i = 2 * s * t + (i - (s + s) * t) := by
      rw [show (s + s) * t = 2 * s * t by ring] at hle ⊢; omega
    rw [e, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; exact hb
  · intro hmod
    refine ⟨i / (2 * s), ?_, ?_, ?_⟩
    · exact (Nat.div_lt_iff_lt_mul h2s).mpr (by rw [mul_comm]; exact hi)
    · rw [show s + s = 2 * s by ring]; exact Nat.mul_div_le i (2 * s)
    · rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff, show s + s = 2 * s by ring,
        ← Nat.mod_eq_sub_mul_div]; exact hmod

theorem swarK_zero (L x r : ℕ) : swarK L 0 x r = x := rfl



noncomputable def swarRound (L r x : ℕ) : ℕ :=
  let s := Nat.shiftLeft 1 r
  let M := repK (Nat.succ (Nat.log2 (Nat.shiftRight L (Nat.succ r))))
    (Nat.sub (Nat.shiftLeft 1 s) 1) (Nat.add s s)
  Nat.add (Nat.land x M) (Nat.land (Nat.shiftRight x s) M)

theorem swarRound_eq (L r x : ℕ) : swarRound L r x =
    (x &&& repK (Nat.log2 (L >>> (r + 1)) + 1) (2 ^ (2 ^ r) - 1) (2 ^ r + 2 ^ r)) +
      ((x >>> 2 ^ r) &&& repK (Nat.log2 (L >>> (r + 1)) + 1) (2 ^ (2 ^ r) - 1) (2 ^ r + 2 ^ r)) := by
  have h1 : Nat.shiftLeft 1 r = 2 ^ r := Nat.one_shiftLeft r
  have h2 : Nat.shiftLeft 1 (2 ^ r) = 2 ^ (2 ^ r) := Nat.one_shiftLeft _
  unfold swarRound; dsimp only; rw [h1, h2]; rfl

theorem swarK_succ (L w x r : ℕ) : swarK L (w + 1) x r = swarK L w (swarRound L r x) (r + 1) := by
  show Bool.rec (motive := fun _ => ℕ) (brk (swarK L w (swarRound L r x) (r + 1)))
    (brk (swarK L w 0 (r + 1))) (Nat.beq (swarRound L r x) 0) = _
  cases hb : Nat.beq (swarRound L r x) 0
  · rfl
  · show brk (swarK L w 0 (r + 1)) = _
    rw [brk_eq, Nat.eq_of_beq_eq_true hb]

theorem swar_cover (L r : ℕ) :
    L < 2 * 2 ^ r * 2 ^ (Nat.log2 (L >>> (r + 1)) + 1) := by
  rw [Nat.shiftRight_eq_div_pow]
  have h1 := @Nat.lt_log2_self (L / 2 ^ (r + 1))
  have h2 : 0 < 2 ^ (r + 1) := by positivity
  have h3 := Nat.lt_mul_div_succ L h2
  calc L < 2 ^ (r + 1) * (L / 2 ^ (r + 1) + 1) := h3
    _ ≤ 2 ^ (r + 1) * 2 ^ (Nat.log2 (L / 2 ^ (r + 1)) + 1) := Nat.mul_le_mul_left _ h1
    _ = 2 * 2 ^ r * 2 ^ (Nat.log2 (L / 2 ^ (r + 1)) + 1) := by ring



theorem swarK_fld (L X : ℕ) : ∀ w r x : ℕ,
    (∀ k, 2 ^ r * (k + 1) ≤ L → fld (2 ^ r) x k = cnt X (2 ^ r * k) (2 ^ r)) →
    ∀ k, 2 ^ (r + w) * (k + 1) ≤ L →
      fld (2 ^ (r + w)) (swarK L w x r) k = cnt X (2 ^ (r + w) * k) (2 ^ (r + w)) := by
  intro w
  induction w with
  | zero => intro r x h k hk; simpa [swarK_zero] using h k hk
  | succ w ih =>
    intro r x h k hk
    rw [swarK_succ, show r + (w + 1) = (r + 1) + w by ring]
    apply ih
    · intro k' hk'
      set s := 2 ^ r
      have hs : 0 < s := by positivity
      have hM := halfMask_repK (Nat.log2 (L >>> (r + 1)) + 1) s hs
      have hcov : L < 2 * s * 2 ^ (Nat.log2 (L >>> (r + 1)) + 1) := swar_cover L r
      have h2 : 2 ^ (r + 1) = 2 * s := by rw [pow_succ]; ring
      rw [h2] at hk' ⊢
      rw [swarRound_eq, fld_swar_round hM (by nlinarith)]
      · rw [h (2 * k') (by nlinarith), h (2 * k' + 1) (by nlinarith),
          show s * (2 * k' + 1) = 2 * s * k' + s by ring, show s * (2 * k') = 2 * s * k' by ring,
          show 2 * s = s + s by ring, cnt_add]
      · intro j hj
        rw [h (2 * j) (by nlinarith), h (2 * j + 1) (by nlinarith)]
        have := cnt_le X (s * (2 * j)) s
        have := cnt_le X (s * (2 * j + 1)) s
        have : 2 * s < 2 ^ (2 * s) := Nat.lt_two_pow_self
        omega
    · rwa [show r + (w + 1) = r + 1 + w by ring] at hk



theorem swarK_block (L X w k : ℕ) (hk : 2 ^ w * (k + 1) ≤ L) :
    ((swarK L w X 0 >>> (2 ^ w * k)) &&& (2 ^ (2 ^ w) - 1)) = cnt X (2 ^ w * k) (2 ^ w) := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have := swarK_fld L X w 0 X (fun k _ => by simpa using fld_one X k) k (by simpa using hk)
  simpa [fld] using this


end SieveImports
