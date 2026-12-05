import Erdos23Certificate90H8CoreLeaf33
import Erdos23Certificate103R1H8CoreAutomorphisms32

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK33 : autos33 = prunedRoots (matrix 6 0xcde) (matrix 6 0xcde) := by
  exact Erdos23Certificate103R1H8Core.autosOK33

end Erdos23Certificate90H8Core

