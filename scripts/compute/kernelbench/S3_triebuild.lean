import MertensMicroDefs2
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
theorem t : tsize (tbuild 20) = 2097151 := by decide +kernel
