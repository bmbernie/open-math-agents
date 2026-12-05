import Erdos23Certificate90H8CoreLeaf53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK53 : autos53 = prunedRoots (matrix 3 0x0) (matrix 3 0x0) := by
  decide +kernel

end Erdos23Certificate90H8Core

