import MertensDiag
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
theorem t : recAcc 1000000 7 = 7 := by decide +kernel
