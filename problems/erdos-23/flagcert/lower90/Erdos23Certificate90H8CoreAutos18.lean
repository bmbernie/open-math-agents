import Erdos23Certificate90H8CoreLeaf18
import Erdos23Certificate103R1H8CoreAutomorphisms16

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK18 : autos18 = prunedRoots (matrix 6 0x5e) (matrix 6 0x5e) := by
  exact Erdos23Certificate103R1H8Core.autosOK17

end Erdos23Certificate90H8Core

