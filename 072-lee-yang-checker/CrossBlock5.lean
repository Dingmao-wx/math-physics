import CrossCore
open Set Filter Topology
set_option exponentiation.threshold 400
open LY
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
theorem lift0312 : liftTest [0, 3, 10, 11] rfl = true := by decide +kernel
theorem lift0315 : liftTest [0, 3, 10, 14] rfl = true := by decide +kernel
theorem lift0316 : liftTest [0, 3, 10, 15] rfl = true := by decide +kernel
theorem lift0318 : liftTest [0, 3, 10, 17] rfl = true := by decide +kernel
theorem lift0324 : liftTest [0, 3, 11, 13] rfl = true := by decide +kernel
theorem lift0326 : liftTest [0, 3, 11, 15] rfl = true := by decide +kernel
theorem lift0327 : liftTest [0, 3, 11, 16] rfl = true := by decide +kernel
theorem lift0378 : liftTest [0, 3, 16, 17] rfl = true := by decide +kernel
theorem lift0404 : liftTest [0, 4, 9, 13] rfl = true := by decide +kernel
theorem lift0405 : liftTest [0, 4, 9, 14] rfl = true := by decide +kernel
theorem lift0407 : liftTest [0, 4, 9, 16] rfl = true := by decide +kernel
theorem lift0408 : liftTest [0, 4, 9, 17] rfl = true := by decide +kernel
