import BaseBitsAll
import PackedSieveSeed

open Finset VerifiedPrimeCount PackedSieveSeed

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem packedHighCount : countPacked 1000000000000 20000 14 1004987 19 allBaseMask = 724 := by
  decide +kernel

theorem packedHighPrimeCard : ((Ioc 1000000000000 1000000020000).filter Nat.Prime).card = 724 := by
  rw [← intervalCount_spec 1000000000000 20000 14 1004987 (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide)]
  rw [← countFromMask_eq 1000000000000 20000 14 1004987 allBaseMask baseMaskCheckedAll]
  rw [← countPacked_eq 1000000000000 20000 14 1004987 19 allBaseMask (by decide)]
  exact packedHighCount

#print axioms packedHighPrimeCard
