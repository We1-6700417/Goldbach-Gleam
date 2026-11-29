"""Generate the kernel-evaluation benchmark files (sieve + popcount up to N, evaluated by `decide +kernel`).

Usage: kernel_bench_gen.py OUT_DIR

Writes KernelBenchDefs.lean (sieve and popcount definitions copied verbatim from the merged
Conjectures/Goldbach/RhSchoenfeldPiAssembly.lean, goldbach-proofs, Apache-2.0, plus a counting wrapper),
a baseline file, and one file per scale N in {2^24, 2^25, 2^26, 1e8} stating the exact number of odd primes
below N.  Stage them as Conjectures.Cuts.KernelBench* inside lean/gp/lean and time `lake build +<module>`;
the kernel time of a scale is its build time minus the baseline's (same imports).

Run everything:  bash scripts/compute/kernel_bench_run.sh
"""
import os
import sys

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
out = sys.argv[1]
os.makedirs(out, exist_ok=True)
NL = chr(10)

DEFS = '''import Mathlib

-- BENCHMARK ONLY.  Kernel bitmask sieve and SWAR popcount copied verbatim from
-- Conjectures/Goldbach/RhSchoenfeldPiAssembly.lean (goldbach-proofs, Apache-2.0).
namespace KernelBench

def firstHit (start p : ℕ) : ℕ :=
  let minVal := if 2 * start + 1 < p * p then p * p else 2 * start + 1
  let rem := minVal % p
  let hit := if rem == 0 then minVal else minVal + (p - rem)
  let oddHit := if hit % 2 == 0 then hit + p else hit
  (oddHit - (2 * start + 1)) / 2

def sievePrime (start W : ℕ) (mask : ℕ) (pp : ℕ × ℕ) : ℕ :=
  let p := pp.1
  let pat := pp.2
  let r := firstHit start p
  if r >= W then mask
  else mask ||| (pat <<< r)

def sieveBlock (start W full : ℕ) (primes : List (ℕ × ℕ)) : ℕ :=
  let comp := primes.foldl (sievePrime start W) 0
  full - (comp &&& full)

def swarMask (W step : ℕ) : ℕ :=
  let period := 2 * step
  let unit := (1 <<< step) - 1
  (((1 <<< W) - 1) / ((1 <<< period) - 1)) * unit

def mkSwarMasksGo : ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, _, acc => acc.reverse
  | fuel + 1, W, step, acc =>
    if step >= W then acc.reverse
    else mkSwarMasksGo fuel W (2 * step) ((step, swarMask W step) :: acc)

def mkSwarMasks (W : ℕ) : List (ℕ × ℕ) :=
  mkSwarMasksGo W W 1 []

def popcountMasks (masks : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  masks.foldl (fun acc sm => (acc &&& sm.2) + ((acc >>> sm.1) &&& sm.2)) x

def isSmallPrimeGo (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else isSmallPrimeGo n fuel (d + 2)

def isSmallPrimeOdd (n : ℕ) : Bool :=
  if n < 3 then false else isSmallPrimeGo n n 3

def mkPat (W p : ℕ) : ℕ :=
  let m := W / p + 1
  ((1 <<< (p * m)) - 1) / ((1 <<< p) - 1)

def oddPrimeTableGo (W : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, acc => acc
  | fuel + 1, k, acc =>
    if k < 3 then acc
    else
      let acc' :=
        if isSmallPrimeOdd k then (k, mkPat W k) :: acc
        else acc
      oddPrimeTableGo W fuel (k - 2) acc'

def oddPrimeTable (N W : ℕ) : List (ℕ × ℕ) :=
  let k0 := if N % 2 == 0 then N - 1 else N
  oddPrimeTableGo W (k0 / 2 + 1) k0 []

-- new below: count the odd primes below N by sieving every block of W bits and popcounting each chunk.
-- Tail recursion with an accumulator, like the precedent's walk (non-tail recursion retains every block's
-- intermediates: measured 8.6 GB at 2^24 and >17 GB at 2^25 on a 48 GB machine).
def countChunks (masks : List (ℕ × ℕ)) (subW subMask : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, pm, acc =>
    countChunks masks subW subMask k (pm >>> subW) (acc + popcountMasks masks (pm &&& subMask))

def countBlocks (W full : ℕ) (ps : List (ℕ × ℕ)) (masks : List (ℕ × ℕ)) (subW subMask : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, b, acc =>
    countBlocks W full ps masks subW subMask n (b + 1)
      (acc + countChunks masks subW subMask (W / subW) (sieveBlock (b * W) W full ps) 0)

def countPrimes (N W limit : ℕ) : ℕ :=
  let full := (1 <<< W) - 1
  countBlocks W full (oddPrimeTable limit W) (mkSwarMasks 2048) 2048 ((1 <<< 2048) - 1) (N / W) 0 0

end KernelBench
'''


def write(name, text):
    with open(os.path.join(out, name), "w", encoding="utf-8", newline="\n") as f:
        f.write(text)


write("KernelBenchDefs.lean", DEFS)
# The sieve marks composites only, so the bit for n = 1 survives and the count equals pi(N) itself.
SCALES = [("24", 16777216, 4096, 1077871), ("25", 33554432, 5792, 2063689),
          ("26", 67108864, 8192, 3957809), ("1e8", 100000000, 10000, 5761455)]
for tag, n, lim, cnt in SCALES:
    lines = ["-- BENCHMARK ONLY: odd primes below %d by a kernel-evaluated sieve (limit %d)." % (n, lim),
             "import Conjectures.Cuts.KernelBenchDefs", "", "open KernelBench", "",
             "set_option maxRecDepth 20000 in",
             "theorem bench_%s : countPrimes %d 131072 %d = %d := by" % (tag, n, lim, cnt),
             "  decide +kernel", ""]
    write("KernelBench%s.lean" % tag, NL.join(lines))
lines = ["-- BENCHMARK ONLY: baseline (same imports, no kernel computation).",
         "import Conjectures.Cuts.KernelBenchDefs", "", "set_option maxRecDepth 20000 in",
         "theorem bench_base : (List.range 100).foldl (fun a b => a + b) 0 = 4950 := by",
         "  decide +kernel", ""]
write("KernelBenchBase.lean", NL.join(lines))
print("wrote", out)
