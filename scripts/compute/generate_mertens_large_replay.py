"""Generate a Lean kernel replay for the large quotients of the 10^12 anchor."""

import argparse
from itertools import islice
from pathlib import Path

from mertens_bucketed_large_probe import large_block_terms


ANCHOR = 10**12
LARGE_END = 999_999


def emit_replay(end: int, block_size: int, output_dir: Path | None, blocks_per_file: int) -> None:
    blocks = [(lo, min(lo + block_size, end)) for lo in range(0, end, block_size)]
    terms = large_block_terms(ANCHOR, 0, end)
    sums = [sum(islice(terms, hi - lo)) for lo, hi in blocks]
    imports = """import BasePrimePages
import PsiAnchorReplay
import PsiLogBucketTable
"""
    namespace = """

namespace MertensPsiFactorial

open Finset MertensFixedLog VerifiedPrimeCount
open scoped ArithmeticFunction.Moebius
"""
    footer = "\nend MertensPsiFactorial\n"
    weight = """
def trillionAnchorWeight : ℕ → ℤ := moebiusReplayWithPrimeFlag (primeFlagFromPages allPrimePages)
"""
    if output_dir is None:
        weight = weight.replace("\ndef", "\nprivate def")
    block_sources = []

    for i, ((lo, hi), total) in enumerate(zip(blocks, sums, strict=True)):
        visibility = "private " if output_dir is None else ""
        block_sources.append(f"""
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
{visibility}theorem block_{i} : anchorUpperLargeBlockWithWeights cachedLogBucket trillionAnchorWeight
    (10 ^ 12) {lo} {hi} = {total} := by decide +kernel
""")
    merged = [f"""
private theorem merged_blocks : anchorUpperLargeBlockWithWeights cachedLogBucket trillionAnchorWeight
    (10 ^ 12) 0 {end} = {sum(sums)} := by
"""]
    for i, (lo, hi) in enumerate(blocks[:-1]):
        merged.append("  rw [← anchorUpperLargeBlockWithWeights_join cachedLogBucket trillionAnchorWeight (10 ^ 12)\n")
        merged.append(f"    (a := {lo}) (b := {hi}) (c := {end}) (by decide) (by decide), block_{i}]\n")
    merged.append(f"  rw [block_{len(blocks) - 1}] <;> norm_num\n")
    merged.append(f"""
theorem trillion_large_replay_bound :
    (scale : ℝ) *
      (∑ d ∈ Ioc 0 {end}, (μ d : ℝ) * Real.log (((10 ^ 12 : ℕ) / d).factorial : ℝ)) ≤
      {sum(sums)} := by
  have hWeight : ∀ d ∈ Ioc 0 {end}, trillionAnchorWeight d = μ d := by
    intro d hd
    have hSmall : d ≤ 1004987 := (mem_Ioc.mp hd).2.trans (by decide)
    exact moebiusReplayWithPrimeFlag_eq _ 1004987 d hSmall
      (fun _ hm => (allPrimeFlag_spec hm).1)
  have h := largeBlock_scaled_le_withWeights cachedLogBucket cachedLogBuckets_checked trillionAnchorWeight
    (10 ^ 12) 0 {end} hWeight
  rw [merged_blocks] at h
  exact h

#print axioms trillion_large_replay_bound
""")
    if output_dir is None:
        print(imports + namespace + weight + "".join(block_sources + merged) + footer, end="")
        return

    def write_module(name: str, source: str) -> None:
        path = output_dir / (name + ".lean")
        if not path.exists() or path.read_text(encoding="utf-8") != source:
            path.write_text(source, encoding="utf-8", newline="\n")

    output_dir.mkdir(parents=True, exist_ok=True)
    write_module("PsiAnchorTrillionWeight", imports + namespace + weight + footer)
    weight_import = "import PsiAnchorTrillionWeight\n"
    batch_imports = [weight_import]
    for first in range(0, len(block_sources), blocks_per_file):
        name = f"PsiAnchorTrillionLargeBatch{first // blocks_per_file:03}"
        batch_imports.append(f"import {name}\n")
        checks = "".join(block_sources[first:first + blocks_per_file])
        write_module(name, weight_import + namespace + checks + footer)
    write_module("PsiAnchorTrillionLargeReplay", "".join(batch_imports) + namespace + "".join(merged) + footer)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--end", type=int, default=LARGE_END)
    parser.add_argument("--block-size", type=int, default=16384)
    parser.add_argument("--output-dir", type=Path, help="write independently compilable Lean batch modules")
    parser.add_argument("--blocks-per-file", type=int, default=2)
    args = parser.parse_args()
    if not 1 <= args.end <= LARGE_END or min(args.block_size, args.blocks_per_file) <= 0:
        parser.error("require 1 <= end <= 999999 and positive block sizes")
    emit_replay(args.end, args.block_size, args.output_dir, args.blocks_per_file)


if __name__ == "__main__":
    main()
