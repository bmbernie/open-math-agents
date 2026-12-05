import Erdos23Certificate90H8CoreLeaf51

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK51 : autos51 = prunedRoots (matrix 4 0x0) (matrix 4 0x0) := by
  decide +kernel

end Erdos23Certificate90H8Core

