import CrossCore
open Set Filter Topology
set_option exponentiation.threshold 400
open LY
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
theorem lift0001 : liftTest [0, 0, 9, 10] rfl = true := by decide +kernel
theorem lift0003 : liftTest [0, 0, 9, 12] rfl = true := by decide +kernel
theorem lift0004 : liftTest [0, 0, 9, 13] rfl = true := by decide +kernel
theorem lift0005 : liftTest [0, 0, 9, 14] rfl = true := by decide +kernel
theorem lift0011 : liftTest [0, 0, 10, 10] rfl = true := by decide +kernel
theorem lift0012 : liftTest [0, 0, 10, 11] rfl = true := by decide +kernel
theorem lift0013 : liftTest [0, 0, 10, 12] rfl = true := by decide +kernel
theorem lift0014 : liftTest [0, 0, 10, 13] rfl = true := by decide +kernel
theorem lift0015 : liftTest [0, 0, 10, 14] rfl = true := by decide +kernel
theorem lift0016 : liftTest [0, 0, 10, 15] rfl = true := by decide +kernel
theorem lift0017 : liftTest [0, 0, 10, 16] rfl = true := by decide +kernel
theorem lift0018 : liftTest [0, 0, 10, 17] rfl = true := by decide +kernel
