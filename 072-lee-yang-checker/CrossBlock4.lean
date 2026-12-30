import CrossCore
open Set Filter Topology
set_option exponentiation.threshold 400
open LY
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
theorem lift0137 : liftTest [0, 1, 12, 16] rfl = true := by decide +kernel
theorem lift0138 : liftTest [0, 1, 12, 17] rfl = true := by decide +kernel
theorem lift0145 : liftTest [0, 1, 13, 14] rfl = true := by decide +kernel
theorem lift0146 : liftTest [0, 1, 13, 15] rfl = true := by decide +kernel
theorem lift0148 : liftTest [0, 1, 13, 17] rfl = true := by decide +kernel
theorem lift0158 : liftTest [0, 1, 14, 17] rfl = true := by decide +kernel
theorem lift0301 : liftTest [0, 3, 9, 10] rfl = true := by decide +kernel
theorem lift0302 : liftTest [0, 3, 9, 11] rfl = true := by decide +kernel
theorem lift0304 : liftTest [0, 3, 9, 13] rfl = true := by decide +kernel
theorem lift0305 : liftTest [0, 3, 9, 14] rfl = true := by decide +kernel
theorem lift0307 : liftTest [0, 3, 9, 16] rfl = true := by decide +kernel
theorem lift0308 : liftTest [0, 3, 9, 17] rfl = true := by decide +kernel
