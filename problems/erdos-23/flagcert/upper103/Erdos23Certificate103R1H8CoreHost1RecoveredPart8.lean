import Erdos23Certificate103R1H8CoreData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem value1_10 : b10 host1 = 0 := by decide +kernel
theorem value1_11 : b11 host1 = 0 := by decide +kernel
theorem value1_12 : b12 host1 = 0 := by decide +kernel
theorem value1_13 : b13 host1 = 0 := by decide +kernel

end Erdos23Certificate103R1H8Core
