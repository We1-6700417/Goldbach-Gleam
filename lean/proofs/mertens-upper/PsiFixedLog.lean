import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MertensFixedLog

open Finset

def scale : ℕ := 2 ^ 50

structure Interval where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq

def Interval.encloses (i : Interval) (x : ℝ) : Prop :=
  (i.lo : ℝ) ≤ (scale : ℝ) * x ∧ (scale : ℝ) * x ≤ (i.hi : ℝ)

def ceilDiv (n d : ℕ) : ℕ := (n + d - 1) / d

theorem div_floor_le (n : ℕ) {d : ℕ} (hd : 0 < d) :
    ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hd)).2
  exact_mod_cast Nat.div_mul_le_self n d

theorem div_le_ceil (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ (ceilDiv n d : ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hd)).2
  have h := (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self (ceilDiv n d))
  change n + d - 1 < (ceilDiv n d + 1) * d at h
  rw [Nat.add_mul, Nat.one_mul] at h
  exact_mod_cast (show n ≤ ceilDiv n d * d by omega)

private def Interval.mul (a b : Interval) : Interval :=
  ⟨a.lo * b.lo / scale, ceilDiv (a.hi * b.hi) scale⟩

private def Interval.twiceDiv (a : Interval) (d : ℕ) : Interval :=
  ⟨2 * a.lo / d, ceilDiv (2 * a.hi) d⟩

private def Interval.add (a b : Interval) : Interval := ⟨a.lo + b.lo, a.hi + b.hi⟩

private theorem mul_encloses {a b : Interval} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a.encloses x) (hb : b.encloses y) :
    (a.mul b).encloses (x * y) := by
  have hScale : 0 < (scale : ℝ) := by norm_num [scale]
  obtain ⟨haL, haU⟩ := ha
  obtain ⟨hbL, hbU⟩ := hb
  have hLow := div_floor_le (a.lo * b.lo) (show 0 < scale by norm_num [scale])
  have hUp := div_le_ceil (a.hi * b.hi) (show 0 < scale by norm_num [scale])
  have hProdL := mul_le_mul haL hbL (Nat.cast_nonneg _) (mul_nonneg hScale.le hx)
  have hProdU := mul_le_mul haU hbU (mul_nonneg hScale.le hy) (Nat.cast_nonneg _)
  simp only [Nat.cast_mul] at hLow hUp
  unfold Interval.encloses Interval.mul
  constructor
  · refine hLow.trans ((div_le_iff₀ hScale).2 ?_)
    convert hProdL using 1
    ring
  · refine ((le_div_iff₀ hScale).2 ?_).trans hUp
    convert hProdU using 1
    ring

private theorem twiceDiv_encloses {a : Interval} {x : ℝ}
    (ha : a.encloses x) {d : ℕ} (hd : 0 < d) :
    (a.twiceDiv d).encloses (2 * x / (d : ℝ)) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨haL, haU⟩ := ha
  have hLow := div_floor_le (2 * a.lo) hd
  have hUp := div_le_ceil (2 * a.hi) hd
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hLow hUp
  unfold Interval.encloses Interval.twiceDiv
  constructor
  · refine hLow.trans ((div_le_iff₀ hdR).2 ?_)
    have h := mul_le_mul_of_nonneg_left haL (by norm_num : (0 : ℝ) ≤ 2)
    convert h using 1
    field_simp
  · refine ((le_div_iff₀ hdR).2 ?_).trans hUp
    have h := mul_le_mul_of_nonneg_left haU (by norm_num : (0 : ℝ) ≤ 2)
    convert h using 1
    field_simp

private theorem add_encloses {a b : Interval} {x y : ℝ}
    (ha : a.encloses x) (hb : b.encloses y) : (a.add b).encloses (x + y) := by
  obtain ⟨haL, haU⟩ := ha
  obtain ⟨hbL, hbU⟩ := hb
  unfold Interval.encloses Interval.add
  push_cast
  rw [mul_add]
  exact ⟨add_le_add haL hbL, add_le_add haU hbU⟩

private def series (sq power : Interval) (j : ℕ) : ℕ → Interval
  | 0 => ⟨0, 0⟩
  | steps + 1 => (power.twiceDiv (2 * j + 1)).add (series sq (power.mul sq) (j + 1) steps)

private theorem series_encloses {sq power : Interval} {y z : ℝ}
    (hz : 0 ≤ z) (hSq : sq.encloses (y ^ 2)) (hPower : power.encloses z)
    (j steps : ℕ) : (series sq power j steps).encloses
      (∑ k ∈ range steps, 2 * (z * (y ^ 2) ^ k) / (2 * ((j + k : ℕ) : ℝ) + 1)) := by
  induction steps generalizing power z j with
  | zero => simp [series, Interval.encloses]
  | succ steps ih =>
    rw [series, sum_range_succ']
    have hNext := mul_encloses hz (sq_nonneg y) hPower hSq
    have hRest := ih (mul_nonneg hz (sq_nonneg y)) hNext (j + 1)
    have hFirst := twiceDiv_encloses hPower (show 0 < 2 * j + 1 by positivity)
    have hRestEq : (∑ k ∈ range steps, 2 * (z * (y ^ 2) ^ (k + 1)) /
        (2 * ((j + (k + 1) : ℕ) : ℝ) + 1)) =
      ∑ k ∈ range steps, 2 * (z * y ^ 2 * (y ^ 2) ^ k) /
        (2 * ((j + 1 + k : ℕ) : ℝ) + 1) := by
      refine sum_congr rfl fun k _ => ?_
      rw [show j + (k + 1) = j + 1 + k by omega, pow_succ]
      ring
    rw [hRestEq]
    simpa only [Nat.add_zero, pow_zero, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat, add_comm] using add_encloses hFirst hRest

private def Interval.bumpUpper (i : Interval) : Interval := ⟨i.lo, i.hi + 1⟩

private theorem bumpUpper_encloses {i : Interval} {p l t : ℝ}
    (hi : i.encloses (2 * p)) (hl : p ≤ 1 / 2 * l)
    (hu : 1 / 2 * l ≤ p + t) (ht : 2 * (scale : ℝ) * t ≤ 1) :
    i.bumpUpper.encloses l := by
  have hScale : 0 ≤ (scale : ℝ) := Nat.cast_nonneg _
  obtain ⟨hFinL, hFinU⟩ := hi
  constructor
  · exact hFinL.trans (mul_le_mul_of_nonneg_left (by linarith only [hl]) hScale)
  · change _ ≤ ((i.hi + 1 : ℕ) : ℝ)
    push_cast
    have h := mul_le_mul_of_nonneg_left hu hScale
    linarith only [hFinU, ht, h]

private theorem series_tail_bound {y b : ℝ} (steps : ℕ) (hy : 0 ≤ y) (hyb : y ≤ b)
    (hb : b < 1) (hBudget : 2 * (scale : ℝ) * b ^ (2 * steps + 1) ≤ 1 - b ^ 2) :
    2 * (scale : ℝ) * (y ^ (2 * steps + 1) / (1 - y ^ 2)) ≤ 1 := by
  have hPow := pow_le_pow_left₀ hy hyb (2 * steps + 1)
  have hSq := pow_le_pow_left₀ hy hyb 2
  have hDenPos : 0 < 1 - y ^ 2 := sub_pos.mpr (pow_lt_one₀ hy (hyb.trans_lt hb) two_ne_zero)
  rw [← mul_div_assoc, div_le_iff₀ hDenPos, one_mul]
  exact (mul_le_mul_of_nonneg_left hPow (by positivity)).trans
    (hBudget.trans (sub_le_sub_left hSq 1))

private def logUnitWith (steps u v : ℕ) : Interval :=
  let num := scale * (u - v)
  let den := u + v
  let argument : Interval := ⟨num / den, ceilDiv num den⟩
  let finite := series (argument.mul argument) argument 0 steps
  finite.bumpUpper

private noncomputable def logArgument (u v : ℕ) : ℝ := ((u : ℝ) - v) / ((u : ℝ) + v)

private theorem logUnitWith_encloses (steps : ℕ) {u v : ℕ} (hv : 0 < v) (hvu : v ≤ u)
    (hTail : 2 * (scale : ℝ) * (logArgument u v ^ (2 * steps + 1) /
      (1 - logArgument u v ^ 2)) ≤ 1) :
    (logUnitWith steps u v).encloses (Real.log ((u : ℝ) / (v : ℝ))) := by
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have hvuR : (v : ℝ) ≤ u := by exact_mod_cast hvu
  have hDen : 0 < (u : ℝ) + v := by positivity
  let y := logArgument u v
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hvuR) hDen.le
  have hyOne : y < 1 := (div_lt_one hDen).2 (by linarith only [hvR])
  have hRatio : (1 + y) / (1 - y) = (u : ℝ) / v := by
    apply (div_eq_div_iff (sub_ne_zero.mpr hyOne.ne') hvR.ne').2
    dsimp [y, logArgument]
    field_simp
    ring
  let argument : Interval := ⟨scale * (u - v) / (u + v), ceilDiv (scale * (u - v)) (u + v)⟩
  have hArg : argument.encloses y := by
    have hn : 0 < u + v := by omega
    have hLow := div_floor_le (scale * (u - v)) hn
    have hUp := div_le_ceil (scale * (u - v)) hn
    simp only [Nat.cast_mul, Nat.cast_sub hvu, Nat.cast_add] at hLow hUp
    exact ⟨by simpa [argument, y, logArgument, mul_div_assoc] using hLow,
      by simpa [argument, y, logArgument, mul_div_assoc] using hUp⟩
  have hMul := mul_encloses hy hy hArg hArg
  rw [← sq] at hMul
  let p : ℝ := ∑ k ∈ range steps, y ^ (2 * k + 1) / (2 * (k : ℝ) + 1)
  have hSum : (∑ k ∈ range steps, 2 * (y * (y ^ 2) ^ k) / (2 * (k : ℝ) + 1)) = 2 * p := by
    unfold p
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hPow : y ^ (2 * k + 1) = (y ^ 2) ^ k * y := calc
      _ = y ^ (2 * k) * y := pow_succ y _
      _ = _ := by rw [pow_mul]
    rw [hPow]
    ring
  have hFinite := series_encloses hy hMul hArg 0 steps
  simp only [Nat.zero_add, hSum] at hFinite
  have hLow := Real.sum_range_le_log_div hy hyOne steps
  have hUp := Real.log_div_le_sum_range_add hy hyOne steps
  rw [hRatio] at hLow hUp
  exact bumpUpper_encloses hFinite hLow hUp hTail

def logUnit (u v : ℕ) : Interval := logUnitWith 20 u v

/-- Directed integer intervals for the logarithm of a ratio between 1 and 2. -/
theorem logUnit_encloses {u v : ℕ} (hv : 0 < v) (hvu : v ≤ u) (huv : u ≤ 2 * v) :
    (logUnit u v).encloses (Real.log ((u : ℝ) / (v : ℝ))) := by
  have hvuR : (v : ℝ) ≤ u := by exact_mod_cast hvu
  have huvR : (u : ℝ) ≤ 2 * (v : ℝ) := by exact_mod_cast huv
  apply logUnitWith_encloses 20 hv hvu
  apply series_tail_bound 20 (b := 1 / 3)
  · exact div_nonneg (sub_nonneg.mpr hvuR) (by positivity)
  · exact (div_le_iff₀ (by positivity)).2 (by linarith only [huvR])
  · norm_num
  · norm_num [scale]

private def Interval.scaleBy (i : Interval) (k : ℕ) : Interval := ⟨k * i.lo, k * i.hi⟩

private theorem scaleBy_encloses {i : Interval} {x : ℝ} (h : i.encloses x) (k : ℕ) :
    (i.scaleBy k).encloses ((k : ℝ) * x) := by
  obtain ⟨hlo, hhi⟩ := h
  unfold Interval.encloses Interval.scaleBy
  push_cast
  rw [mul_left_comm (scale : ℝ) (k : ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg k)⟩

def logRatio (u v : ℕ) : Interval :=
  let k := Nat.log 2 (u / v)
  ((logUnit 2 1).scaleBy k).add (logUnit u (v * 2 ^ k))

/-- The directed computation reduces an arbitrary ratio to the interval `[1, 2]`. -/
theorem logRatio_encloses {u v : ℕ} (hv : 0 < v) (hvu : v ≤ u) :
    (logRatio u v).encloses (Real.log ((u : ℝ) / (v : ℝ))) := by
  let k := Nat.log 2 (u / v)
  have hquot : 0 < u / v := (Nat.le_div_iff_mul_le hv).2 (by simpa using hvu)
  have hlo : v * 2 ^ k ≤ u := by
    simpa [k, Nat.mul_comm] using (Nat.le_div_iff_mul_le hv).1
      (Nat.pow_log_le_self 2 hquot.ne')
  have hhi : u ≤ 2 * (v * 2 ^ k) := by
    have h := (Nat.div_lt_iff_lt_mul hv).1
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (u / v))
    simpa [k, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h.le
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have huR : 0 < (u : ℝ) := by exact_mod_cast hv.trans_le hvu
  have hFactor : (u : ℝ) / (v : ℝ) = (2 : ℝ) ^ k * ((u : ℝ) / ((v * 2 ^ k : ℕ) : ℝ)) := by
    push_cast
    field_simp
  rw [hFactor, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hBase : (logUnit 2 1).encloses (Real.log 2) := by
    simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using
      logUnit_encloses (u := 2) (v := 1) (by decide) (by decide) (by decide)
  exact add_encloses (scaleBy_encloses hBase k) (logUnit_encloses (by positivity) hlo hhi)

private theorem shortLog_encloses {u v : ℕ} (hv : 0 < v) (hvu : v ≤ u)
    (hNear : 1024 * u ≤ 1025 * v) :
    (logUnitWith 2 u v).encloses (Real.log ((u : ℝ) / (v : ℝ))) := by
  have hvuR : (v : ℝ) ≤ u := by exact_mod_cast hvu
  have hNearR : 1024 * (u : ℝ) ≤ 1025 * (v : ℝ) := by exact_mod_cast hNear
  apply logUnitWith_encloses 2 hv hvu
  apply series_tail_bound 2 (b := 1 / 2048)
  · exact div_nonneg (sub_nonneg.mpr hvuR) (by positivity)
  · exact (div_le_iff₀ (by positivity)).2 (by linarith only [hvuR, hNearR])
  · norm_num
  · norm_num [scale]

private def logTwoCached : Interval := ⟨780414346020661, 780414346020685⟩

private theorem logTwoCached_encloses : logTwoCached.encloses (Real.log 2) := by
  rw [show logTwoCached = logUnit 2 1 by decide]
  simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using
    logUnit_encloses (u := 2) (v := 1) (by decide) (by decide) (by decide)

/-- Check each of the 1024 cached base ratios against the long-series evaluator. -/
def checkLogBuckets (table : ℕ → Interval) : Bool :=
  (List.range' 1024 1024).all fun b => decide (table b = logUnit b 1024)

/-- Use a cached base ratio and two series terms for its small residual. -/
def logRatioBucketed (table : ℕ → Interval) (u v : ℕ) : Interval :=
  let k := Nat.log 2 (u / v)
  let w := v * 2 ^ k
  let b := 1024 * u / w
  (((logTwoCached.scaleBy k).add (table b)).add (logUnitWith 2 (1024 * u) (b * w)))

theorem logRatioBucketed_encloses (table : ℕ → Interval) (hCheck : checkLogBuckets table = true)
    {u v : ℕ} (hv : 0 < v) (hvu : v ≤ u) :
    (logRatioBucketed table u v).encloses (Real.log ((u : ℝ) / (v : ℝ))) := by
  let k := Nat.log 2 (u / v)
  let w := v * 2 ^ k
  let b := 1024 * u / w
  have hw : 0 < w := by dsimp [w]; positivity
  have hquot : 0 < u / v := (Nat.le_div_iff_mul_le hv).2 (by simpa using hvu)
  have hlu : w ≤ u := by
    simpa [w, k, Nat.mul_comm] using (Nat.le_div_iff_mul_le hv).1
      (Nat.pow_log_le_self 2 hquot.ne')
  have huu : u < 2 * w := by
    have h := (Nat.div_lt_iff_lt_mul hv).1
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (u / v))
    simpa [w, k, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  have hbl : 1024 ≤ b := (Nat.le_div_iff_mul_le hw).2 (Nat.mul_le_mul_left _ hlu)
  have hbu : b < 2048 := by
    apply (Nat.div_lt_iff_lt_mul hw).2
    simpa only [← Nat.mul_assoc, show (1024 : ℕ) * 2 = 2048 by decide] using
      Nat.mul_lt_mul_of_pos_left huu (by decide : 0 < (1024 : ℕ))
  have hbpos : 0 < b := by omega
  have hDen : 0 < b * w := Nat.mul_pos hbpos hw
  have hLow : b * w ≤ 1024 * u := Nat.div_mul_le_self _ _
  have hHi : 1024 * u < (b + 1) * w := (Nat.div_lt_iff_lt_mul hw).1 (Nat.lt_succ_self b)
  rw [Nat.add_mul, Nat.one_mul] at hHi
  have hNear : 1024 * (1024 * u) ≤ 1025 * (b * w) := by
    have hDiv := Nat.mul_le_mul_right w hbl
    omega
  have hMem : b ∈ List.range' 1024 1024 := by
    rw [List.mem_range']
    exact ⟨b - 1024, by omega, by simp; omega⟩
  have hTable : table b = logUnit b 1024 := of_decide_eq_true (List.all_eq_true.mp hCheck b hMem)
  have hBucket : (table b).encloses (Real.log ((b : ℝ) / 1024)) := by
    rw [hTable]
    exact logUnit_encloses (by decide) hbl (by omega)
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hbpos
  have huR : 0 < (u : ℝ) := by exact_mod_cast hv.trans_le hvu
  have hDenR : 0 < ((b * w : ℕ) : ℝ) := by exact_mod_cast hDen
  have hNumR : 0 < ((1024 * u : ℕ) : ℝ) := by push_cast; positivity
  have hFactor : (u : ℝ) / (v : ℝ) = (2 : ℝ) ^ k * ((b : ℝ) / 1024) *
      (((1024 * u : ℕ) : ℝ) / ((b * w : ℕ) : ℝ)) := by
    dsimp [w]
    push_cast
    field_simp
  rw [hFactor, Real.log_mul (by positivity) (div_pos hNumR hDenR).ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  exact add_encloses (add_encloses (scaleBy_encloses logTwoCached_encloses k) hBucket)
    (shortLog_encloses hDen hLow hNear)

end MertensFixedLog
