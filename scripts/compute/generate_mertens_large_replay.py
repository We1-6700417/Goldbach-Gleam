"""Generate a Lean kernel replay for the large quotients of the 10^12 anchor."""

import argparse
from itertools import islice

from mertens_bucketed_large_probe import large_block_terms


ANCHOR = 10**12
LARGE_END = 999_999


def emit_replay(end: int, block_size: int) -> None:
    blocks = [(lo, min(lo + block_size, end)) for lo in range(0, end, block_size)]
    terms = large_block_terms(ANCHOR, 0, end)
    sums = [sum(islice(terms, hi - lo)) for lo, hi in blocks]
    print("""import BasePrimePages
import PsiAnchorReplay
import PsiLogBucketTable

namespace MertensPsiFactorial

open Finset MertensFixedLog VerifiedPrimeCount
open scoped ArithmeticFunction.Moebius

private def anchorWeight : ℕ → ℤ := moebiusReplayWithPrimeFlag (primeFlagFromPages allPrimePages)
""")
    for i, ((lo, hi), total) in enumerate(zip(blocks, sums, strict=True)):
        print(f"""set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
private theorem block_{i} : anchorUpperLargeBlockWithWeights cachedLogBucket anchorWeight
    (10 ^ 12) {lo} {hi} = {total} := by decide +kernel
""")
    print(f"""private theorem merged_blocks : anchorUpperLargeBlockWithWeights cachedLogBucket anchorWeight
    (10 ^ 12) 0 {end} = {sum(sums)} := by""")
    for i, (lo, hi) in enumerate(blocks[:-1]):
        print("  rw [← anchorUpperLargeBlockWithWeights_join cachedLogBucket anchorWeight (10 ^ 12)")
        print(f"    (a := {lo}) (b := {hi}) (c := {end}) (by decide) (by decide), block_{i}]")
    print(f"  rw [block_{len(blocks) - 1}]; norm_num")
    print(f"""
theorem trillion_large_replay_bound :
    (scale : ℝ) *
      (∑ d ∈ Ioc 0 {end}, (μ d : ℝ) * Real.log (((10 ^ 12 : ℕ) / d).factorial : ℝ)) ≤
      {sum(sums)} := by
  have hWeight : ∀ d ∈ Ioc 0 {end}, anchorWeight d = μ d := by
    intro d hd
    have hSmall : d ≤ 1004987 := (mem_Ioc.mp hd).2.trans (by decide)
    exact moebiusReplayWithPrimeFlag_eq _ 1004987 d hSmall
      (fun _ hm => (allPrimeFlag_spec hm).1)
  have h := largeBlock_scaled_le_withWeights cachedLogBucket cachedLogBuckets_checked anchorWeight
    (10 ^ 12) 0 {end} hWeight
  rw [merged_blocks] at h
  exact h

#print axioms trillion_large_replay_bound

end MertensPsiFactorial""")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--end", type=int, default=LARGE_END)
    parser.add_argument("--block-size", type=int, default=16384)
    args = parser.parse_args()
    if not 1 <= args.end <= LARGE_END or args.block_size <= 0:
        parser.error("require 1 <= end <= 999999 and a positive block size")
    emit_replay(args.end, args.block_size)


if __name__ == "__main__":
    main()
