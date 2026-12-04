import MertensMicroDefs2
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
theorem t : recWalk (buildList 7 100000 1 []) = 700000 := by decide +kernel
