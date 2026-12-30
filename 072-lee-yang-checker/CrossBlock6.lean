import CrossCore
open Set Filter Topology
set_option exponentiation.threshold 400
open LY
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
theorem lift0413 : liftTest [0, 4, 10, 12] rfl = true := by decide +kernel
theorem lift0415 : liftTest [0, 4, 10, 14] rfl = true := by decide +kernel
theorem lift0418 : liftTest [0, 4, 10, 17] rfl = true := by decide +kernel
theorem lift0426 : liftTest [0, 4, 11, 15] rfl = true := by decide +kernel
theorem lift0427 : liftTest [0, 4, 11, 16] rfl = true := by decide +kernel
theorem lift0505 : liftTest [0, 5, 9, 14] rfl = true := by decide +kernel
theorem lift0507 : liftTest [0, 5, 9, 16] rfl = true := by decide +kernel
theorem lift0513 : liftTest [0, 5, 10, 12] rfl = true := by decide +kernel
theorem lift0518 : liftTest [0, 5, 10, 17] rfl = true := by decide +kernel
