import Erdos23Certificate90H8CoreLeaf41

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK41 : autos41 = prunedRoots (matrix 4 0xc) (matrix 4 0xc) := by
  decide +kernel

end Erdos23Certificate90H8Core

