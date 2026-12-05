import Erdos23Certificate87To88Pruned

namespace Erdos23Certificate87To88
open Erdos23Enumeration
set_option maxRecDepth 22000
set_option maxHeartbeats 0

theorem checked220 : computedScore 0x1010473 < 0 := by
  decide +kernel

end Erdos23Certificate87To88
