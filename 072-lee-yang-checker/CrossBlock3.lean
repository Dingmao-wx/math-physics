import CrossCore
open Set Filter Topology
set_option exponentiation.threshold 400
open LY
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
theorem lift0102 : liftTest [0, 1, 9, 11] rfl = true := by decide +kernel
theorem lift0103 : liftTest [0, 1, 9, 12] rfl = true := by decide +kernel
theorem lift0104 : liftTest [0, 1, 9, 13] rfl = true := by decide +kernel
theorem lift0105 : liftTest [0, 1, 9, 14] rfl = true := by decide +kernel
theorem lift0106 : liftTest [0, 1, 9, 15] rfl = true := by decide +kernel
theorem lift0107 : liftTest [0, 1, 9, 16] rfl = true := by decide +kernel
theorem lift0108 : liftTest [0, 1, 9, 17] rfl = true := by decide +kernel
theorem lift0123 : liftTest [0, 1, 11, 12] rfl = true := by decide +kernel
theorem lift0124 : liftTest [0, 1, 11, 13] rfl = true := by decide +kernel
theorem lift0125 : liftTest [0, 1, 11, 14] rfl = true := by decide +kernel
theorem lift0134 : liftTest [0, 1, 12, 13] rfl = true := by decide +kernel
theorem lift0135 : liftTest [0, 1, 12, 14] rfl = true := by decide +kernel
