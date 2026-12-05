import Erdos23Certificate103R1H8CoreData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem value10_18 : b18 host10 = 1812555235723215094113600 := by decide +kernel
theorem value10_19 : b19 host10 = 3310858685479795628365440 := by decide +kernel

end Erdos23Certificate103R1H8Core
