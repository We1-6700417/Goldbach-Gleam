import FourWindowTable

open Finset
namespace MixedCircle.Wheel.FourWindow

def Cap.val (c : Cap) (x E : ℚ) : ℚ := (c.a:ℚ)*x/10000000 + c.e*E

theorem cap_add (c b : Cap) {x E r u v : ℚ} {p : ℕ} (hp : 0 < p)
    (hx : 0 ≤ x) (hc : r ≤ c.val x E)
    (hu : u ≤ b.val (x/p) E) (hv : v ≤ b.val (x/p) E) :
    r+u+v ≤ (c.merge b p).val x E := by
  have hi : (0:ℤ) < p := by exact_mod_cast hp
  have he : 2*b.a ≤ ((2*b.a)/(p:ℤ)+1)*(p:ℤ) := by
    have h := Int.emod_lt_of_pos (2*b.a) hi
    have hh := Int.emod_add_ediv_mul (2*b.a) p
    rw [add_mul,one_mul]
    omega
  have hr : (2:ℚ)*b.a ≤ (↑((2*b.a)/(p:ℤ)+1):ℚ)*p := by exact_mod_cast he
  have hpq : (0:ℚ) < p := by exact_mod_cast hp
  have hq : 2*(b.a:ℚ)*(x/p) ≤ (↑((2*b.a)/(p:ℤ)+1):ℚ)*x := by
    rw [← mul_div_assoc,div_le_iff₀ hpq]
    linarith only [mul_le_mul_of_nonneg_right hr hx]
  refine le_trans (add_le_add (add_le_add hc hu) hv) ?_
  unfold Cap.merge Cap.val
  push_cast at hq ⊢
  linarith only [hq]

structure Valid (t : Table) (x E y : ℚ) : Prop where
  zero : y ≤ hi.val x E
  one : -y ≤ t.one.val x E
  two : y ≤ t.two.val x E
  three : -y ≤ t.three.val x E

theorem start {x E y : ℚ} (h : |y-x| ≤ E) : Valid (grid []) x E y := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor <;> norm_num [grid,hi,lo,Cap.val] <;> linarith

theorem update {x E y u v z : ℚ} {p : ℕ} {ps : List ℕ} (hp : 0 < p)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : z = y-u-v)
    (a : Valid (grid ps) x E y) (b : Valid (grid ps) (x/p) E u)
    (c : Valid (grid ps) (x/p) E v) :
    Valid (grid (p::ps)) x E z := by
  rw [grid]
  constructor
  · exact le_trans (by linarith only [hz,hu,hv] : z ≤ y) a.zero
  · rw [show -z = -y+u+v by linarith only [hz]]
    exact cap_add _ _ hp hx a.one b.zero c.zero
  · rw [show z = y+ -u+ -v by linarith only [hz]]
    exact cap_add _ _ hp hx a.two b.one c.one
  · rw [show -z = -y+u+v by linarith only [hz]]
    exact cap_add _ _ hp hx a.three b.two c.two

def other (n p : ℕ) := if p ∣ n then 1 else n

def cut (n : ℕ) (W : Finset ℕ) : List ℕ → Finset ℕ
  | [] => W
  | p::ps => avoid (avoid (cut n W ps) p 0) p (other n p)

theorem cut_valid (n : ℕ) (W : Finset ℕ) {B E : ℚ} (hB : 0 ≤ B)
    (baseBound : ∀ d z : ℕ, 0 < d → (∀ p ∈ base, Nat.Coprime d p) →
      |res W d z - B/d| ≤ E)
    (ps : List ℕ) (hpos : ∀ p ∈ ps, 1 < p)
    (hco : (ps ++ base).Pairwise Nat.Coprime)
    (d z : ℕ) (hd : 0 < d) (hcs : ∀ p ∈ ps ++ base, d.Coprime p) :
    Valid (grid ps) (B/d) E (res (cut n W ps) d z) := by
  induction ps generalizing d z with
  | nil => exact start (baseBound d z hd hcs)
  | cons p ps ih =>
    obtain ⟨hc,ht⟩ := List.pairwise_cons.mp hco
    have hp := hpos p List.mem_cons_self
    have cop := hcs p List.mem_cons_self
    have hs : ∀ q ∈ ps, 1 < q := fun q hq => hpos q (List.mem_cons_of_mem p hq)
    have hd' : ∀ q ∈ ps ++ base, d.Coprime q :=
      fun q hq => hcs q (List.mem_cons_of_mem p hq)
    have hh := ih hs ht d z hd hd'
    have hp' : 0 < p := by omega
    have hc' (a : ℕ) : Valid (grid ps) (B/d/p) E (res (cut n W ps) (d*p) a) := by
      have hk := ih hs ht (d*p) a (Nat.mul_pos hd hp') (fun q hq => (hd' q hq).mul_left (hc q hq))
      rw [Nat.cast_mul, show B / ((d:ℚ)*p) = B/d/p by ring] at hk
      exact hk
    have hn : ¬p ∣ other n p := by
      unfold other
      split
      · intro h
        have := Nat.eq_one_of_dvd_one h
        omega
      · assumption
    have h := remove_both (cut n W ps) cop z (other n p)
    rw [ite_eq_right hn] at h
    rw [cut]
    refine update hp' (by positivity) ?_ ?_ h hh (hc' _) (hc' _) <;>
      unfold res <;> positivity

end MixedCircle.Wheel.FourWindow
