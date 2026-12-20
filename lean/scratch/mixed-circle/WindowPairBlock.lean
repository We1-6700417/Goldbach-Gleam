import MixedOrthogonality
import Mathlib.Tactic.Primality

namespace MixedCircle.WindowPairBlock

private theorem pair_of_prime {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : n - p = q) (hi : H / 2 < p ∧ p ≤ H) : p ∈ pairs n :=
  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hi, hp⟩, he.symm ▸ hq⟩

private theorem prime_500000000000000281 : Nat.Prime 500000000000000281 := by
  primality (cert := .witnesses [
    .lucas { root := 13, primeFactors := [2, 3, 5, 11, 2707, 12720820727] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 41] },
    .lucas { root := 5, primeFactors := [2, 23, 419, 659999] },
    .lucas { root := 7, primeFactors := [2, 329999] },
    .lucas { root := 13, primeFactors := [2, 164999] },
    .lucas { root := 7, primeFactors := [2, 82499] },
    .lucas { root := 6, primeFactors := [2, 13, 19, 167] }])

private theorem prime_500000000000000287 : Nat.Prime 500000000000000287 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 83333333333333381] },
    .lucas { root := 2, primeFactors := [2, 5, 11, 2707, 12720820727] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 41] },
    .lucas { root := 5, primeFactors := [2, 23, 419, 659999] },
    .lucas { root := 7, primeFactors := [2, 329999] },
    .lucas { root := 13, primeFactors := [2, 164999] },
    .lucas { root := 7, primeFactors := [2, 82499] },
    .lucas { root := 6, primeFactors := [2, 13, 19, 167] }])

private theorem prime_500000000000000327 : Nat.Prime 500000000000000327 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 1129, 221434898139947] },
    .lucas { root := 11, primeFactors := [2, 3, 47] },
    .lucas { root := 2, primeFactors := [2, 110717449069973] },
    .lucas { root := 2, primeFactors := [2, 757, 2311, 15821959] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 7, 11] },
    .lucas { root := 15, primeFactors := [2, 3, 83, 31771] },
    .lucas { root := 10, primeFactors := [2, 3, 5, 353] }])

private theorem prime_500000000000000393 : Nat.Prime 500000000000000393 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 17, 97, 37901758641601] },
    .lucas { root := 17, primeFactors := [2, 3, 5, 7, 41, 61, 64433] },
    .lucas { root := 3, primeFactors := [2, 4027] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 61] }])

private theorem prime_500000000000000831 : Nat.Prime 500000000000000831 := by
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 5, 11, 107, 367, 115751726437] },
    .lucas { root := 2, primeFactors := [2, 3, 67, 143969809] },
    .lucas { root := 17, primeFactors := [2, 3, 83, 36137] },
    .lucas { root := 3, primeFactors := [2, 4517] },
    .lucas { root := 2, primeFactors := [2, 1129] },
    .lucas { root := 11, primeFactors := [2, 3, 47] }])

private theorem prime_500000000000000897 : Nat.Prime 500000000000000897 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 11, 599, 592844134163] },
    .lucas { root := 5, primeFactors := [2, 7, 29, 281, 5196467] },
    .lucas { root := 2, primeFactors := [2, 11, 109, 197] }])

private theorem prime_500000000000001247 : Nat.Prime 500000000000001247 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 27777777777777847] },
    .lucas { root := 5, primeFactors := [2, 3, 7, 13, 3913465451927] },
    .lucas { root := 5, primeFactors := [2, 59, 33164961457] },
    .lucas { root := 5, primeFactors := [2, 3, 11, 2803, 22409] },
    .lucas { root := 2, primeFactors := [2, 3, 467] },
    .lucas { root := 3, primeFactors := [2, 2801] },
    .lucas { root := 3, primeFactors := [2, 5, 7] }])

private theorem prime_500000000000001421 : Nat.Prime 500000000000001421 := by
  primality (cert := .witnesses [
    .lucas { root := 6, primeFactors := [2, 3, 5, 607, 13728720483251] },
    .lucas { root := 6, primeFactors := [2, 5, 1511, 1997, 18199] },
    .lucas { root := 11, primeFactors := [2, 5, 151] },
    .lucas { root := 2, primeFactors := [2, 499] },
    .lucas { root := 11, primeFactors := [2, 3, 337] }])

private theorem prime_500000000000003029 : Nat.Prime 500000000000003029 := by
  primality (cert := .witnesses [
    .lucas { root := 10, primeFactors := [2, 3, 29, 59, 1373, 5912170591] },
    .lucas { root := 2, primeFactors := [2, 7] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 197072353] },
    .lucas { root := 10, primeFactors := [2, 3, 76031] },
    .lucas { root := 7, primeFactors := [2, 5, 7603] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 181] }])

private theorem prime_500000000000003621 : Nat.Prime 500000000000003621 := by
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 5, 13, 1423, 1351424401319] },
    .lucas { root := 3, primeFactors := [2, 3, 79] },
    .lucas { root := 11, primeFactors := [2, 23, 29378791333] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 17, 151, 28901] },
    .lucas { root := 3, primeFactors := [2, 5, 17] }])

private theorem prime_500000000000005157 : Nat.Prime 500000000000005157 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 137, 912408759124097] },
    .lucas { root := 3, primeFactors := [2, 13, 17, 1193, 2079713] },
    .lucas { root := 3, primeFactors := [2, 149] },
    .lucas { root := 3, primeFactors := [2, 17, 3823] },
    .lucas { root := 3, primeFactors := [2, 3, 7, 13] }])

private theorem prime_500000000000005847 : Nat.Prime 500000000000005847 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 11, 43, 503, 95525253247] },
    .lucas { root := 3, primeFactors := [2, 3, 15920875541] },
    .lucas { root := 2, primeFactors := [2, 5, 23, 34610599] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 5297] },
    .lucas { root := 3, primeFactors := [2, 331] }])

private theorem prime_500000000000007491 : Nat.Prime 500000000000007491 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 5, 251, 607, 2879, 113989783] },
    .lucas { root := 7, primeFactors := [2, 1439] },
    .lucas { root := 7, primeFactors := [2, 719] },
    .lucas { root := 3, primeFactors := [2, 3, 541, 35117] },
    .lucas { root := 2, primeFactors := [2, 8779] },
    .lucas { root := 11, primeFactors := [2, 3, 7, 11, 19] }])

private theorem prime_500000000000007623 : Nat.Prime 500000000000007623 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 31, 137, 1153, 51053843221] },
    .lucas { root := 5, primeFactors := [2, 3] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 19, 67, 79, 8461] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 47] }])

private theorem prime_500000000000007877 : Nat.Prime 500000000000007877 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 53, 401, 1960507536191] },
    .lucas { root := 7, primeFactors := [2, 5, 7, 53, 743, 711223] },
    .lucas { root := 6, primeFactors := [2, 3, 113, 1049] },
    .lucas { root := 3, primeFactors := [2, 131] }])

private theorem prime_500000000000009297 : Nat.Prime 500000000000009297 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 31, 1187, 849254015273] },
    .lucas { root := 2, primeFactors := [2, 593] },
    .lucas { root := 3, primeFactors := [2, 13, 628146461] },
    .lucas { root := 2, primeFactors := [2, 5, 19, 53, 31189] },
    .lucas { root := 13, primeFactors := [2, 3, 23, 113] }])

private theorem prime_500000000000009473 : Nat.Prime 500000000000009473 := by
  primality (cert := .witnesses [
    .lucas { root := 10, primeFactors := [2, 3, 217013888888893] },
    .lucas { root := 5, primeFactors := [2, 3, 157, 38395946371] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 139, 1453, 6337] },
    .lucas { root := 2, primeFactors := [2, 3, 11] },
    .lucas { root := 10, primeFactors := [2, 3, 11] }])

private theorem prime_500000000000010281 : Nat.Prime 500000000000010281 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 5, 233, 307, 174749409347] },
    .lucas { root := 2, primeFactors := [2, 19, 242035193] },
    .lucas { root := 3, primeFactors := [2, 7, 919, 4703] },
    .lucas { root := 5, primeFactors := [2, 2351] },
    .lucas { root := 13, primeFactors := [2, 5, 47] }])

private theorem prime_500000000000010607 : Nat.Prime 500000000000010607 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 2347, 11835440041661] },
    .lucas { root := 3, primeFactors := [2, 3, 17, 23] },
    .lucas { root := 7, primeFactors := [2, 5, 591772002083] },
    .lucas { root := 2, primeFactors := [2, 31, 61, 331, 472721] },
    .lucas { root := 3, primeFactors := [2, 5, 19, 311] }])

private theorem prime_500000000000010659 : Nat.Prime 500000000000010659 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 250000000000005329] },
    .lucas { root := 3, primeFactors := [2, 23, 101, 167, 40276743113] },
    .lucas { root := 3, primeFactors := [2, 23, 71, 173, 251] }])

private theorem prime_500000000000010899 : Nat.Prime 500000000000010899 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 17, 41, 1231, 291372914207] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 41] },
    .lucas { root := 5, primeFactors := [2, 11, 2237, 5920529] },
    .lucas { root := 2, primeFactors := [2, 13, 43] },
    .lucas { root := 3, primeFactors := [2, 370033] },
    .lucas { root := 7, primeFactors := [2, 3, 13, 593] }])

private theorem prime_500000000000018003 : Nat.Prime 500000000000018003 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 19, 149, 1663, 53101634617] },
    .lucas { root := 3, primeFactors := [2, 3, 277] },
    .lucas { root := 5, primeFactors := [2, 3, 81946967] },
    .lucas { root := 5, primeFactors := [2, 40973483] },
    .lucas { root := 2, primeFactors := [2, 11, 509, 3659] },
    .lucas { root := 2, primeFactors := [2, 31, 59] }])

private theorem prime_500000000000022707 : Nat.Prime 500000000000022707 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 41, 67, 91008372770299] },
    .lucas { root := 2, primeFactors := [2, 3, 61, 137, 293, 313, 733] }])

private theorem prime_500000000000033339 : Nat.Prime 500000000000033339 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 13, 17, 733, 118713581641] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 227, 484229] },
    .lucas { root := 2, primeFactors := [2, 17, 7121] },
    .lucas { root := 3, primeFactors := [2, 5, 89] }])

private theorem prime_500000000000052073 : Nat.Prime 500000000000052073 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 17, 73, 139, 167, 723195491] },
    .lucas { root := 2, primeFactors := [2, 5, 947, 76367] },
    .lucas { root := 5, primeFactors := [2, 38183] },
    .lucas { root := 5, primeFactors := [2, 17, 1123] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 17] }])

private theorem prime_500000000000054051 : Nat.Prime 500000000000054051 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 5, 7, 1428571428571583] },
    .lucas { root := 5, primeFactors := [2, 191, 271, 13799689231] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 459989641] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 11, 116159] },
    .lucas { root := 7, primeFactors := [2, 7, 8297] },
    .lucas { root := 3, primeFactors := [2, 17, 61] }])

private theorem prime_500000000000074547 : Nat.Prime 500000000000074547 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 7, 17, 19, 110570544007093] },
    .lucas { root := 2, primeFactors := [2, 3, 13, 17, 514731691] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 11, 519931] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 53, 109] }])

private theorem prime_500000000000120801 : Nat.Prime 500000000000120801 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 5, 307, 2035830618893] },
    .lucas { root := 2, primeFactors := [2, 7, 72708236389] },
    .lucas { root := 2, primeFactors := [2, 3, 224408137] },
    .lucas { root := 5, primeFactors := [2, 3, 9350339] },
    .lucas { root := 2, primeFactors := [2, 4675169] },
    .lucas { root := 3, primeFactors := [2, 146099] },
    .lucas { root := 2, primeFactors := [2, 17, 4297] },
    .lucas { root := 5, primeFactors := [2, 3, 179] }])

private theorem prime_3246994889972131877 : Nat.Prime 3246994889972131877 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 257, 2473, 1277216069729] },
    .lucas { root := 5, primeFactors := [2, 3, 103] },
    .lucas { root := 3, primeFactors := [2, 43, 928209353] },
    .lucas { root := 3, primeFactors := [2, 7, 43, 53, 1039] },
    .lucas { root := 3, primeFactors := [2, 3, 173] }])

private theorem prime_3246994889972178167 : Nat.Prime 3246994889972178167 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 1623497444986089083] },
    .lucas { root := 2, primeFactors := [2, 373, 2843, 765483655819] },
    .lucas { root := 2, primeFactors := [2, 7, 29] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 47, 387783007] },
    .lucas { root := 3, primeFactors := [2, 3, 13, 382429] },
    .lucas { root := 2, primeFactors := [2, 3, 3541] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 59] }])

private theorem prime_3246994889972198669 : Nat.Prime 3246994889972198669 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 29, 27991335258381023] },
    .lucas { root := 5, primeFactors := [2, 11, 19, 137, 488795013767] },
    .lucas { root := 5, primeFactors := [2, 244397506883] },
    .lucas { root := 2, primeFactors := [2, 19, 41, 156866179] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 3734909] },
    .lucas { root := 2, primeFactors := [2, 61, 15307] },
    .lucas { root := 3, primeFactors := [2, 3, 2551] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 17] }])

private theorem prime_3246994889972200621 : Nat.Prime 3246994889972200621 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 5, 11, 1639896409076869] },
    .lucas { root := 2, primeFactors := [2, 3, 73, 229, 908310463] },
    .lucas { root := 3, primeFactors := [2, 3, 307, 493111] },
    .lucas { root := 13, primeFactors := [2, 3, 5, 5479] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 83] }])

private theorem prime_3246994889972219363 : Nat.Prime 3246994889972219363 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 173, 409, 22944690207133] },
    .lucas { root := 2, primeFactors := [2, 3, 61, 107, 292945843] },
    .lucas { root := 3, primeFactors := [2, 3, 7, 43, 67, 269] }])

private theorem prime_3246994889972229989 : Nat.Prime 3246994889972229989 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 29, 281, 397, 250915095049] },
    .lucas { root := 13, primeFactors := [2, 3, 523, 19990049] },
    .lucas { root := 3, primeFactors := [2, 13, 29, 1657] },
    .lucas { root := 11, primeFactors := [2, 3, 23] }])

private theorem prime_3246994889972234683 : Nat.Prime 3246994889972234683 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 1693, 319649034255979] },
    .lucas { root := 2, primeFactors := [2, 3, 47] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 23, 1217, 2179, 124781] },
    .lucas { root := 3, primeFactors := [2, 19] },
    .lucas { root := 7, primeFactors := [2, 3, 11] },
    .lucas { root := 3, primeFactors := [2, 5, 17, 367] }])

private theorem prime_3246994889972241833 : Nat.Prime 3246994889972241833 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 337, 1109, 1086000864913] },
    .lucas { root := 2, primeFactors := [2, 277] },
    .lucas { root := 7, primeFactors := [2, 3, 2513890891] },
    .lucas { root := 12, primeFactors := [2, 3, 5, 7, 16421] },
    .lucas { root := 2, primeFactors := [2, 5, 821] }])

private theorem prime_3246994889972242067 : Nat.Prime 3246994889972242067 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 7, 331, 700689445397549] },
    .lucas { root := 2, primeFactors := [2, 67, 2614512855961] },
    .lucas { root := 19, primeFactors := [2, 3, 5, 17, 142402661] },
    .lucas { root := 2, primeFactors := [2, 5, 23, 309571] },
    .lucas { root := 10, primeFactors := [2, 3, 5, 17, 607] }])

private theorem prime_3246994889972242117 : Nat.Prime 3246994889972242117 := by
  primality (cert := .witnesses [
    .lucas { root := 6, primeFactors := [2, 3, 151, 1627, 1101376634759] },
    .lucas { root := 3, primeFactors := [2, 3, 271] },
    .lucas { root := 7, primeFactors := [2, 550688317379] },
    .lucas { root := 2, primeFactors := [2, 17, 101, 373, 429929] },
    .lucas { root := 3, primeFactors := [2, 61, 881] }])

private theorem prime_3246994889972242417 : Nat.Prime 3246994889972242417 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 7, 929, 3467411290913] },
    .lucas { root := 3, primeFactors := [2, 108356602841] },
    .lucas { root := 13, primeFactors := [2, 5, 131, 20678741] },
    .lucas { root := 3, primeFactors := [2, 5, 29, 101, 353] }])

private theorem prime_3246994889972243203 : Nat.Prime 3246994889972243203 := by
  primality (cert := .witnesses [
    .lucas { root := 14, primeFactors := [2, 3, 13, 19, 168534978198497] },
    .lucas { root := 3, primeFactors := [2, 7, 13, 47, 1231404739] },
    .lucas { root := 2, primeFactors := [2, 3, 205234123] },
    .lucas { root := 3, primeFactors := [2, 3, 34205687] },
    .lucas { root := 5, primeFactors := [2, 37, 462239] },
    .lucas { root := 7, primeFactors := [2, 7, 137, 241] }])

private theorem prime_3246994889972243387 : Nat.Prime 3246994889972243387 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 29, 55982670516762817] },
    .lucas { root := 10, primeFactors := [2, 3, 53, 67, 82111069823] },
    .lucas { root := 5, primeFactors := [2, 23, 1785023257] },
    .lucas { root := 7, primeFactors := [2, 3, 17, 307, 14251] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 19] }])

private theorem prime_3246994889972244841 : Nat.Prime 3246994889972244841 := by
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 3, 5, 11, 13, 317, 709, 1693, 497281] },
    .lucas { root := 2, primeFactors := [2, 3, 47] },
    .lucas { root := 13, primeFactors := [2, 3, 5, 7, 37] }])

private theorem prime_3246994889972245081 : Nat.Prime 3246994889972245081 := by
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 3, 5, 751, 4003297936051] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 7, 3812664701] },
    .lucas { root := 2, primeFactors := [2, 5, 13, 61, 48079] },
    .lucas { root := 6, primeFactors := [2, 3, 2671] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 89] }])

private theorem prime_3246994889972245231 : Nat.Prime 3246994889972245231 := by
  primality (cert := .witnesses [
    .lucas { root := 6, primeFactors := [2, 3, 5, 7, 13, 13070059533761] },
    .lucas { root := 3, primeFactors := [2, 5, 40843936043] },
    .lucas { root := 2, primeFactors := [2, 7, 13, 41, 61, 1471] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 7] }])

private theorem prime_3246994889972246827 : Nat.Prime 3246994889972246827 := by
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 3, 7, 53, 1381, 352080126707] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 23] },
    .lucas { root := 2, primeFactors := [2, 7, 11, 2286234589] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 37, 468107] },
    .lucas { root := 2, primeFactors := [2, 59, 3967] },
    .lucas { root := 6, primeFactors := [2, 3, 661] }])

private theorem prime_3246994889972247551 : Nat.Prime 3246994889972247551 := by
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 5, 31, 61, 73, 107, 4396564351] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 9770143] },
    .lucas { root := 6, primeFactors := [2, 3, 19, 85703] },
    .lucas { root := 5, primeFactors := [2, 73, 587] }])

private theorem prime_3246994889972249113 : Nat.Prime 3246994889972249113 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 45097151249614571] },
    .lucas { root := 2, primeFactors := [2, 5, 389, 11593098007613] },
    .lucas { root := 2, primeFactors := [2, 11, 479, 550061587] },
    .lucas { root := 5, primeFactors := [2, 3, 47, 97, 6703] },
    .lucas { root := 5, primeFactors := [2, 3, 1117] },
    .lucas { root := 2, primeFactors := [2, 3, 31] }])

private theorem prime_3246994889972249651 : Nat.Prime 3246994889972249651 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 5, 13, 29, 172254370820809] },
    .lucas { root := 11, primeFactors := [2, 3, 101, 113, 628867559] },
    .lucas { root := 11, primeFactors := [2, 11, 167, 171167] },
    .lucas { root := 5, primeFactors := [2, 23, 61] }])

private theorem prime_3246994889972249701 : Nat.Prime 3246994889972249701 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 5, 19, 569648226310921] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 17, 401, 77373047] },
    .lucas { root := 5, primeFactors := [2, 38686523] },
    .lucas { root := 2, primeFactors := [2, 7, 29, 95287] },
    .lucas { root := 3, primeFactors := [2, 3, 15881] },
    .lucas { root := 3, primeFactors := [2, 5, 397] }])

private theorem prime_3246994889972251279 : Nat.Prime 3246994889972251279 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 7, 53, 277, 1867, 2820540617] },
    .lucas { root := 2, primeFactors := [2, 3, 311] },
    .lucas { root := 3, primeFactors := [2, 929, 379513] },
    .lucas { root := 5, primeFactors := [2, 3, 7, 251] }])

private theorem prime_3246994889972251291 : Nat.Prime 3246994889972251291 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 5, 47, 89, 1093, 1429, 613559] },
    .lucas { root := 5, primeFactors := [2, 3, 7, 13] },
    .lucas { root := 6, primeFactors := [2, 3, 7, 17] },
    .lucas { root := 7, primeFactors := [2, 11, 167] }])

private theorem prime_3246994889972251459 : Nat.Prime 3246994889972251459 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 499, 1084500631253257] },
    .lucas { root := 10, primeFactors := [2, 3, 7, 41, 22492546691] },
    .lucas { root := 2, primeFactors := [2, 5, 2249254669] },
    .lucas { root := 2, primeFactors := [2, 3, 187437889] },
    .lucas { root := 26, primeFactors := [2, 3, 11, 19, 173] }])

private theorem prime_3246994889972251819 : Nat.Prime 3246994889972251819 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 113, 4789078008808631] },
    .lucas { root := 13, primeFactors := [2, 5, 17, 28171047110639] },
    .lucas { root := 11, primeFactors := [2, 14085523555319] },
    .lucas { root := 13, primeFactors := [2, 7042761777659] },
    .lucas { root := 2, primeFactors := [2, 29, 113, 1074574577] },
    .lucas { root := 3, primeFactors := [2, 31, 41, 53, 997] }])

private theorem prime_3246994889972251841 : Nat.Prime 3246994889972251841 := by
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 5, 1459, 2027, 3431014759] },
    .lucas { root := 3, primeFactors := [2, 3] },
    .lucas { root := 2, primeFactors := [2, 1013] },
    .lucas { root := 6, primeFactors := [2, 3, 47, 4055573] },
    .lucas { root := 2, primeFactors := [2, 1013893] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 7681] },
    .lucas { root := 17, primeFactors := [2, 3, 5] }])

private theorem prime_3246994889972252297 : Nat.Prime 3246994889972252297 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 17, 23874962426266561] },
    .lucas { root := 47, primeFactors := [2, 3, 5, 7, 97, 347, 105553397] },
    .lucas { root := 2, primeFactors := [2, 13, 2029873] },
    .lucas { root := 7, primeFactors := [2, 3, 13, 3253] },
    .lucas { root := 2, primeFactors := [2, 3, 271] }])

private theorem prime_3246994889972252299 : Nat.Prime 3246994889972252299 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 11, 811, 20220670888741] },
    .lucas { root := 22, primeFactors := [2, 3, 5, 7, 151, 35426383] },
    .lucas { root := 5, primeFactors := [2, 3, 5904397] },
    .lucas { root := 5, primeFactors := [2, 3, 164011] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 7, 11, 71] }])

private theorem prime_3246994889972252317 : Nat.Prime 3246994889972252317 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 30064767499743077] },
    .lucas { root := 2, primeFactors := [2, 19, 149, 157, 16910573507] },
    .lucas { root := 2, primeFactors := [2, 17, 1621, 306829] },
    .lucas { root := 2, primeFactors := [2, 3, 5] },
    .lucas { root := 10, primeFactors := [2, 3, 947] }])

private theorem prime_3246994889972252401 : Nat.Prime 3246994889972252401 := by
  primality (cert := .witnesses [
    .lucas { root := 13, primeFactors := [2, 3, 5, 23, 41, 1879, 1527080341] },
    .lucas { root := 6, primeFactors := [2, 3, 313] },
    .lucas { root := 10, primeFactors := [2, 3, 5, 25451339] },
    .lucas { root := 2, primeFactors := [2, 11, 37, 31267] },
    .lucas { root := 2, primeFactors := [2, 3, 193] }])

private theorem pair_3746994889972252672 : 500000000000000831 ∈ pairs 3746994889972252672 := by
  exact pair_of_prime prime_500000000000000831 prime_3246994889972251841 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252674 : 500000000000005847 ∈ pairs 3746994889972252674 := by
  exact pair_of_prime prime_500000000000005847 prime_3246994889972246827 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252676 : 500000000000009473 ∈ pairs 3746994889972252676 := by
  exact pair_of_prime prime_500000000000009473 prime_3246994889972243203 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252678 : 500000000000120801 ∈ pairs 3746994889972252678 := by
  exact pair_of_prime prime_500000000000120801 prime_3246994889972131877 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252680 : 500000000000003029 ∈ pairs 3746994889972252680 := by
  exact pair_of_prime prime_500000000000003029 prime_3246994889972249651 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252682 : 500000000000000281 ∈ pairs 3746994889972252682 := by
  exact pair_of_prime prime_500000000000000281 prime_3246994889972252401 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252684 : 500000000000009297 ∈ pairs 3746994889972252684 := by
  exact pair_of_prime prime_500000000000009297 prime_3246994889972243387 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252686 : 500000000000018003 ∈ pairs 3746994889972252686 := by
  exact pair_of_prime prime_500000000000018003 prime_3246994889972234683 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252688 : 500000000000000287 ∈ pairs 3746994889972252688 := by
  exact pair_of_prime prime_500000000000000287 prime_3246994889972252401 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252690 : 500000000000000393 ∈ pairs 3746994889972252690 := by
  exact pair_of_prime prime_500000000000000393 prime_3246994889972252297 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252692 : 500000000000000393 ∈ pairs 3746994889972252692 := by
  exact pair_of_prime prime_500000000000000393 prime_3246994889972252299 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252694 : 500000000000052073 ∈ pairs 3746994889972252694 := by
  exact pair_of_prime prime_500000000000052073 prime_3246994889972200621 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252696 : 500000000000022707 ∈ pairs 3746994889972252696 := by
  exact pair_of_prime prime_500000000000022707 prime_3246994889972229989 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252698 : 500000000000010281 ∈ pairs 3746994889972252698 := by
  exact pair_of_prime prime_500000000000010281 prime_3246994889972242417 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252700 : 500000000000001421 ∈ pairs 3746994889972252700 := by
  exact pair_of_prime prime_500000000000001421 prime_3246994889972251279 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252702 : 500000000000033339 ∈ pairs 3746994889972252702 := by
  exact pair_of_prime prime_500000000000033339 prime_3246994889972219363 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252704 : 500000000000007623 ∈ pairs 3746994889972252704 := by
  exact pair_of_prime prime_500000000000007623 prime_3246994889972245081 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252706 : 500000000000001247 ∈ pairs 3746994889972252706 := by
  exact pair_of_prime prime_500000000000001247 prime_3246994889972251459 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252708 : 500000000000005157 ∈ pairs 3746994889972252708 := by
  exact pair_of_prime prime_500000000000005157 prime_3246994889972247551 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252710 : 500000000000000393 ∈ pairs 3746994889972252710 := by
  exact pair_of_prime prime_500000000000000393 prime_3246994889972252317 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252712 : 500000000000001421 ∈ pairs 3746994889972252712 := by
  exact pair_of_prime prime_500000000000001421 prime_3246994889972251291 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252714 : 500000000000074547 ∈ pairs 3746994889972252714 := by
  exact pair_of_prime prime_500000000000074547 prime_3246994889972178167 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252716 : 500000000000000897 ∈ pairs 3746994889972252716 := by
  exact pair_of_prime prime_500000000000000897 prime_3246994889972251819 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252718 : 500000000000007877 ∈ pairs 3746994889972252718 := by
  exact pair_of_prime prime_500000000000007877 prime_3246994889972244841 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252720 : 500000000000054051 ∈ pairs 3746994889972252720 := by
  exact pair_of_prime prime_500000000000054051 prime_3246994889972198669 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252722 : 500000000000007491 ∈ pairs 3746994889972252722 := by
  exact pair_of_prime prime_500000000000007491 prime_3246994889972245231 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252724 : 500000000000010607 ∈ pairs 3746994889972252724 := by
  exact pair_of_prime prime_500000000000010607 prime_3246994889972242117 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252726 : 500000000000010659 ∈ pairs 3746994889972252726 := by
  exact pair_of_prime prime_500000000000010659 prime_3246994889972242067 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252728 : 500000000000000327 ∈ pairs 3746994889972252728 := by
  exact pair_of_prime prime_500000000000000327 prime_3246994889972252401 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252730 : 500000000000003029 ∈ pairs 3746994889972252730 := by
  exact pair_of_prime prime_500000000000003029 prime_3246994889972249701 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252732 : 500000000000010899 ∈ pairs 3746994889972252732 := by
  exact pair_of_prime prime_500000000000010899 prime_3246994889972241833 (by decide) (by unfold H; decide)

private theorem pair_3746994889972252734 : 500000000000003621 ∈ pairs 3746994889972252734 := by
  exact pair_of_prime prime_500000000000003621 prime_3246994889972249113 (by decide) (by unfold H; decide)

theorem block_pair_exists {k : ℕ} (hk : k < 32) :
    ∃ p ∈ pairs (L + 2*k), True := by
  interval_cases k
  · exact ⟨500000000000000831, pair_3746994889972252672, trivial⟩
  · exact ⟨500000000000005847, pair_3746994889972252674, trivial⟩
  · exact ⟨500000000000009473, pair_3746994889972252676, trivial⟩
  · exact ⟨500000000000120801, pair_3746994889972252678, trivial⟩
  · exact ⟨500000000000003029, pair_3746994889972252680, trivial⟩
  · exact ⟨500000000000000281, pair_3746994889972252682, trivial⟩
  · exact ⟨500000000000009297, pair_3746994889972252684, trivial⟩
  · exact ⟨500000000000018003, pair_3746994889972252686, trivial⟩
  · exact ⟨500000000000000287, pair_3746994889972252688, trivial⟩
  · exact ⟨500000000000000393, pair_3746994889972252690, trivial⟩
  · exact ⟨500000000000000393, pair_3746994889972252692, trivial⟩
  · exact ⟨500000000000052073, pair_3746994889972252694, trivial⟩
  · exact ⟨500000000000022707, pair_3746994889972252696, trivial⟩
  · exact ⟨500000000000010281, pair_3746994889972252698, trivial⟩
  · exact ⟨500000000000001421, pair_3746994889972252700, trivial⟩
  · exact ⟨500000000000033339, pair_3746994889972252702, trivial⟩
  · exact ⟨500000000000007623, pair_3746994889972252704, trivial⟩
  · exact ⟨500000000000001247, pair_3746994889972252706, trivial⟩
  · exact ⟨500000000000005157, pair_3746994889972252708, trivial⟩
  · exact ⟨500000000000000393, pair_3746994889972252710, trivial⟩
  · exact ⟨500000000000001421, pair_3746994889972252712, trivial⟩
  · exact ⟨500000000000074547, pair_3746994889972252714, trivial⟩
  · exact ⟨500000000000000897, pair_3746994889972252716, trivial⟩
  · exact ⟨500000000000007877, pair_3746994889972252718, trivial⟩
  · exact ⟨500000000000054051, pair_3746994889972252720, trivial⟩
  · exact ⟨500000000000007491, pair_3746994889972252722, trivial⟩
  · exact ⟨500000000000010607, pair_3746994889972252724, trivial⟩
  · exact ⟨500000000000010659, pair_3746994889972252726, trivial⟩
  · exact ⟨500000000000000327, pair_3746994889972252728, trivial⟩
  · exact ⟨500000000000003029, pair_3746994889972252730, trivial⟩
  · exact ⟨500000000000010899, pair_3746994889972252732, trivial⟩
  · exact ⟨500000000000003621, pair_3746994889972252734, trivial⟩

end MixedCircle.WindowPairBlock
