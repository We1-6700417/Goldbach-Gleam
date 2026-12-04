import MertensDiag
set_option maxRecDepth 400000
set_option maxHeartbeats 0

/-- 100 chunks of 100000 additions: 10^7 loop steps with bounded recursion depth. -/
def chunked (chunks size acc : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun a => a) (fun _ ih a => ih (recAccAdd size a)) chunks acc

theorem t : chunked 100 100000 0 = 10000000 := by decide +kernel