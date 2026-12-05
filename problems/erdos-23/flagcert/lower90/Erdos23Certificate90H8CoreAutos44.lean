import Erdos23Certificate90H8CoreLeaf44

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK44 : autos44 = prunedRoots (matrix 2 0x1) (matrix 2 0x1) := by
  decide +kernel

end Erdos23Certificate90H8Core

