import Erdos23Certificate90H8CoreLeaf50

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK50 : autos50 = prunedRoots (matrix 4 0xd) (matrix 4 0xd) := by
  decide +kernel

end Erdos23Certificate90H8Core

