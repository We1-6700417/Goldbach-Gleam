"""Generate a Lean file that checks candidate glue relations between open desk tasks.

Usage: glue_check.py DETAILS_DIR OUT_LEAN

Each `example (h1 : A) (h2 : B) : C` asks whether task C follows from tasks A and B by a range split
(plus removing the absolute value).  Compiled with `lake build +Conjectures.Cuts.GlueCheckTmp` inside the
working clone; this is a feasibility check only, not a desk proof (the desk proof must be named after its
module and pass the guard + checklemma).
"""
import sys, json, glob, os
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
dd, out = sys.argv[1], sys.argv[2]
det = {}
for p in glob.glob(os.path.join(dd, "*.json")):
    t = json.load(open(p, encoding="utf-8")); det[t["id"]] = t["statement"]
full = {i.replace("L-goldbach-cut-", "")[:8]: i for i in det}
S = lambda k: det[full[k]]
M0B = ("have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / "
       "(↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ")


M0 = ("(Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) "
      "+ (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)))")


def strip_have(stmt):
    """Replace `have x1 : ℝ := M0; body` by `body[M0/x1]` (the body refers to the constant as `x1`)."""
    assert stmt.startswith(M0B), "statement does not start with the M0 let"
    body = stmt[len(M0B):]
    assert body.count("+ x1 +") == 1, body
    return body.replace("+ x1 +", "+ " + M0 + " +")


TEMPLATE = """import Mathlib
import ResearchSupport.Defs

-- (a) cut-7e2611df from cut-6692165c and cut-0bd618e7
example (h1 : {a1}) (h2 : {a2}) : {a0} := by
  have h1' : {sa1} := h1
  have h2' : {sa2} := h2
  intro x hx0 hx1
  by_cases hx : x ≤ (10 : ℝ) ^ (15 : ℕ)
  · exact h1' x hx0 hx
  · exact h2' x (lt_of_not_ge hx)

-- (b) cut-beaa3a0a (lower bound on [1e6, 1e10]) from the two two-sided pieces
example (h1 : {b1}) (h2 : {b2}) : {b0} := by
  intro x hxlo hxhi
  by_cases hx : x ≤ (10 : ℝ) ^ (8 : ℕ)
  · exact (abs_le.mp (h1 x hxlo hx)).1
  · exact (abs_le.mp (h2 x (le_of_lt (lt_of_not_ge hx)) hxhi)).1

-- (c) cut-44924341 (lower bound on [1e10, 1e19]) from the two two-sided pieces
example (h1 : {c1}) (h2 : {c2}) : {c0} := by
  intro x hxlo hxhi
  by_cases hx : x ≤ (10 : ℝ) ^ (14 : ℕ)
  · exact (abs_le.mp (h1 x hxlo hx)).1
  · exact (abs_le.mp (h2 x (le_of_lt (lt_of_not_ge hx)) hxhi)).1

-- (d) cut-2e9a920e (upper bound on [1e14, 1e19]) from three upper pieces
example (h1 : {d1}) (h2 : {d2}) (h3 : {d3}) : {d0} := by
  intro x hxlo hxhi
  by_cases hx : x ≤ (10 : ℝ) ^ (15 : ℕ)
  · exact h1 x hxlo hx
  · by_cases hy : x ≤ (10 : ℝ) ^ (17 : ℕ)
    · exact h2 x (le_of_lt (lt_of_not_ge hx)) hy
    · exact h3 x (le_of_lt (lt_of_not_ge hy)) hxhi

-- (e) cut-3034fd8e (two-sided on [1e15, 1e19]) from two upper pieces and one lower piece
example (h1 : {e1}) (h2 : {e2}) (h3 : {e3}) : {e0} := by
  intro x hxlo hxhi
  apply abs_le.mpr
  constructor
  · have hN : (10 : ℕ) ^ (14 : ℕ) ≤ (10 : ℕ) ^ (15 : ℕ) := by decide
    have h14 : (10 : ℝ) ^ (14 : ℕ) ≤ x :=
      (by exact_mod_cast hN : (10 : ℝ) ^ (14 : ℕ) ≤ (10 : ℝ) ^ (15 : ℕ)).trans hxlo
    have h : x - Chebyshev.psi x ≤ 0.94 * √x := h3 x h14 hxhi
    linarith
  · by_cases hx : x ≤ (10 : ℝ) ^ (17 : ℕ)
    · exact h1 x hxlo hx
    · exact h2 x (le_of_lt (lt_of_not_ge hx)) hxhi

-- (f) cut-205278aa (Lambda-sum form on [5e10, 1e11]) from the real-valued two-sided piece
example (h1 : {f1}) : {f0} := by
  intro n hn0 hn1
  have hn0' : (10 : ℝ) ^ (10 : ℕ) ≤ (n : ℝ) := by
    have hN : (10 : ℕ) ^ (10 : ℕ) ≤ 50000000000 := by decide
    exact_mod_cast hN.trans hn0
  have hn1' : (n : ℝ) ≤ (10 : ℝ) ^ (14 : ℕ) := by
    have hN : (10 : ℕ) ^ (11 : ℕ) ≤ (10 : ℕ) ^ (14 : ℕ) := by decide
    exact_mod_cast hn1.trans hN
  have h := h1 (n : ℝ) hn0' hn1'
  have hr : Finset.Icc 0 n = Finset.range (n + (1 : ℕ)) := by
    ext x
    simp
  have e : ∑ x4 ∈ Finset.range (n + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 = Chebyshev.psi (n : ℝ) := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, hr]
  rw [e]
  convert h using 1 <;> norm_num
"""
vals = dict(a0=S("7e2611df"), a1=S("6692165c"), a2=S("0bd618e7"), sa1=strip_have(S("6692165c")), sa2=strip_have(S("0bd618e7")),
            b0=S("beaa3a0a"), b1=S("72976370"), b2=S("8e78ac21"),
            c0=S("44924341"), c1=S("79e31153"), c2=S("b5b9f08c"),
            d0=S("2e9a920e"), d1=S("e4c40d6a"), d2=S("e0184e7f"), d3=S("fb1d3b36"),
            e0=S("3034fd8e"), e1=S("e0184e7f"), e2=S("fb1d3b36"), e3=S("f6cbb030"),
            f0=S("205278aa"), f1=S("79e31153"))
open(out, "w", encoding="utf-8", newline="\n").write(TEMPLATE.format(**vals))
print("wrote", out)
