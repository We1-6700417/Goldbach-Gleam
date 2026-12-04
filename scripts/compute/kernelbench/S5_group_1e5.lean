import MertensMicroDefs2
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
theorem t : recGroup (10^12) (buildList 7 100000 1 []) 100000 = 6999930000700 := by decide +kernel
