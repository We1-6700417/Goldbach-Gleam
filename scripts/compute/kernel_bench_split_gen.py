"""Generate a benchmark where every block gets its own `decide +kernel` (separate kernel checks).

Usage: kernel_bench_split_gen.py OUT_DIR NBLOCKS LIMIT [W] [--literal]

The single-run benchmark (kernel_bench_gen.py) retains ~80 KB per (prime x block) sieve step, so memory grows
like N * sqrt N: 8 GB for 128 blocks, >17 GB for 256.  This file tests whether splitting the walk into one
theorem per block bounds the memory (each kernel check gets its own caches).  The statements are true for any
value: `countBlock b % 2 < 2` still forces the kernel to evaluate the block fully.

With --literal the base primes are written as a list of numerals instead of being found by trial division
(oddPrimeTable), which the kernel otherwise redoes for every block.
"""
import os
import sys

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
args = [a for a in sys.argv[1:] if not a.startswith("--")]
literal = "--literal" in sys.argv
out, nblocks, limit = args[0], int(args[1]), int(args[2])
W = int(args[3]) if len(args) > 3 else 131072
NL = chr(10)


def primes_upto(n):
    return [p for p in range(3, n + 1, 2) if all(p % d for d in range(3, int(p ** 0.5) + 1, 2))]


head = ["import Conjectures.Cuts.KernelBenchDefs", "", "open KernelBench", "",
        "-- BENCHMARK ONLY: %d blocks of %d bits, base primes up to %d, one kernel check per block%s."
        % (nblocks, W, limit, ", literal prime list" if literal else ""),
        "def Wb : ℕ := %d" % W]
if literal:
    ps = primes_upto(limit)
    head += ["def primesList : List ℕ :="]
    for i in range(0, len(ps), 16):
        head.append("  [" + ", ".join(str(p) for p in ps[i:i + 16]) + ("]" if i + 16 >= len(ps) else "") + ("" if i + 16 >= len(ps) else " ++"))
    head += ["def psb : List (ℕ × ℕ) := primesList.map (fun p => (p, mkPat Wb p))"]
else:
    head += ["def psb : List (ℕ × ℕ) := oddPrimeTable %d Wb" % limit]
head += ["def fullb : ℕ := (1 <<< Wb) - 1",
         "def masksb : List (ℕ × ℕ) := mkSwarMasks 2048",
         "def countBlock (b : ℕ) : ℕ :=",
         "  countChunks masksb 2048 ((1 <<< 2048) - 1) (Wb / 2048) (sieveBlock (b * Wb) Wb fullb psb) 0", ""]
for b in range(nblocks):
    head += ["set_option maxRecDepth 20000 in",
             "theorem blk_%d : countBlock %d %% 2 < 2 := by" % (b, b),
             "  decide +kernel", ""]
with open(os.path.join(out, "KernelBenchSplit.lean"), "w", encoding="utf-8", newline="\n") as f:
    f.write(NL.join(head))
print("wrote KernelBenchSplit.lean with", nblocks, "blocks", "(literal table)" if literal else "")
