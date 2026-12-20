"""Generate a kernel-checkable witness block for the prescribed window.

The script uses deterministic 64-bit Miller--Rabin only to locate candidates.
Every primality fact used by Lean is emitted as a recursive Lucas certificate
for Mathlib's ``primality`` tactic.  The resulting block is deliberately small
and is a local certificate, not a replacement for the all-target theorem.
"""
from __future__ import annotations

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).parent))
from window_pair_probe import L, is_prime_64, odd_candidates
from window_pair_witnesses import witnesses

COUNT = 32
OUTPUT = Path(__file__).resolve().parents[2] / "lean/scratch/mixed-circle/WindowPairBlock.lean"


def find_pair(n: int) -> tuple[int, int, tuple[str, ...], tuple[str, ...]]:
    for p in odd_candidates(n):
        q = n - p
        if not (is_prime_64(p) and is_prime_64(q)):
            continue
        wp = witnesses(p)
        wq = witnesses(q)
        if wp is not None and wq is not None:
            return p, q, wp, wq
    raise RuntimeError(f"no certified pair found for {n}")


def generate() -> str:
    rows = []
    certs: dict[int, tuple[str, ...]] = {}
    for k in range(COUNT):
        n = L + 2 * k
        p, q, wp, wq = find_pair(n)
        rows.append((n, p, q))
        certs[p] = wp
        certs[q] = wq

    out = [
        "import MixedOrthogonality",
        "import Mathlib.Tactic.Primality",
        "",
        "namespace MixedCircle.WindowPairBlock",
        "",
        "private theorem pair_of_prime {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)",
        "    (he : n - p = q) (hi : H / 2 < p ∧ p ≤ H) : p ∈ pairs n :=",
        "  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hi, hp⟩, he.symm ▸ hq⟩",
        "",
    ]
    for p in sorted(certs):
        out += [
            f"private theorem prime_{p} : Nat.Prime {p} := by",
            "  primality (cert := .witnesses [",
            "    " + ",\n    ".join(certs[p]) + "])",
            "",
        ]
    for n, p, q in rows:
        out += [
            f"private theorem pair_{n} : {p} ∈ pairs {n} := by",
            f"  exact pair_of_prime prime_{p} prime_{q} (by decide) (by unfold H; decide)",
            "",
        ]
    cases = []
    for n, p, _q in rows:
        cases.append(f"  · exact ⟨{p}, pair_{n}, trivial⟩")
    out += [
        "theorem block_pair_exists {k : ℕ} (hk : k < 32) :",
        "    ∃ p ∈ pairs (L + 2*k), True := by",
        "  interval_cases k",
        *cases,
        "",
        "end MixedCircle.WindowPairBlock",
        "",
    ]
    return "\n".join(out)


if __name__ == "__main__":
    OUTPUT.write_text(generate(), encoding="utf-8")
    print(OUTPUT)
