import MertensLoopBenchDefs
set_option maxRecDepth 400000
set_option maxHeartbeats 0
theorem t : (fill 7 100000 10 Array.empty).size = 1000000 := by decide +kernel
