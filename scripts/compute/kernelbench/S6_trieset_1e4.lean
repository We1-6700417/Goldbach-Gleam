import MertensMicroDefs2
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
theorem t : recGets (recSets 20 10000 (tbuild 20) 12345 0) 20 100000 12345 0 = 50085000 := by decide +kernel
