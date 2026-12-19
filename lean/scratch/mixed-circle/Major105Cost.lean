import Mathlib.Tactic.NormNum

/- Integer upper rounding of the 105 denominators, in units of 10^(-12).
   This checks the numerical total only. See the accompanying derivation
   for the analytic bounds that give rise to the summands. -/
namespace MixedCircle.Major105

def primes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103]

def factors (d : ℕ) : ℕ × ℕ :=
  primes.foldl (fun fg p =>
    if d % p = 0 then
      (fg.1 / p * (p-1), if d % (p*p) = 0 then 0 else fg.2 * (2*p-3))
    else fg) (d,1)

def linearUp (d f g i j : ℕ) : ℕ :=
  let num := g * ((12000*d + 250*(420+d))*i + (12000*d + 377*(420+d))*j)
  (10^12 * num) / (3000*d*200000000*f*f) + 1

def quadraticUp (d f i j : ℕ) : ℕ :=
  let num := 210 * (4*d*d + 840*d + 55125) * i * j
  (10^12 * num) / (200000000^2 * f*d*d) + 1

def cost (d : ℕ) : ℕ :=
  let (f,g) := factors d
  let r := if d % 4 = 2 then d/2 else d
  let i := 96*r + 20*f
  let j := 336*r + 43*f
  linearUp d f g i j + quadraticUp d f i j

def total (k : ℕ) : ℕ :=
  (List.range k).foldl (fun s a => s + cost (a+1)) 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem total_lt : total 105 < 3000000000 := by decide +kernel

#print axioms total_lt
end MixedCircle.Major105
