import Erdos23Certificate90H8CoreLeaf43
import Erdos23Certificate103R1H8CoreAutomorphisms16

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK43 : autos43 = prunedRoots (matrix 6 0x4a3) (matrix 6 0x4a3) := by
  exact Erdos23Certificate103R1H8Core.autosOK22

end Erdos23Certificate90H8Core

