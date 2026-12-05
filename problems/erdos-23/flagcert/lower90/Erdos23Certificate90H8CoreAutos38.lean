import Erdos23Certificate90H8CoreLeaf38

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK38 : autos38 = prunedRoots (matrix 4 0x1e) (matrix 4 0x1e) := by
  decide +kernel

end Erdos23Certificate90H8Core

