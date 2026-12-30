import CrossCore
open Set Filter Topology
set_option exponentiation.threshold 400
open LY
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
theorem lift0034 : liftTest [0, 0, 12, 13] rfl = true := by decide +kernel
theorem lift0035 : liftTest [0, 0, 12, 14] rfl = true := by decide +kernel
theorem lift0036 : liftTest [0, 0, 12, 15] rfl = true := by decide +kernel
theorem lift0037 : liftTest [0, 0, 12, 16] rfl = true := by decide +kernel
theorem lift0038 : liftTest [0, 0, 12, 17] rfl = true := by decide +kernel
theorem lift0044 : liftTest [0, 0, 13, 13] rfl = true := by decide +kernel
theorem lift0045 : liftTest [0, 0, 13, 14] rfl = true := by decide +kernel
theorem lift0047 : liftTest [0, 0, 13, 16] rfl = true := by decide +kernel
theorem lift0048 : liftTest [0, 0, 13, 17] rfl = true := by decide +kernel
theorem lift0055 : liftTest [0, 0, 14, 14] rfl = true := by decide +kernel
theorem lift0057 : liftTest [0, 0, 14, 16] rfl = true := by decide +kernel
theorem lift0101 : liftTest [0, 1, 9, 10] rfl = true := by decide +kernel
