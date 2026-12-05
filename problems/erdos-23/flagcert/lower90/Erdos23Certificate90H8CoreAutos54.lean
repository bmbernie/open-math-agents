import Erdos23Certificate90H8CoreLeaf54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK54 : autos54 = prunedRoots (matrix 3 0x1) (matrix 3 0x1) := by
  decide +kernel

end Erdos23Certificate90H8Core

