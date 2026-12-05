import Erdos23Certificate90H8CoreLeaf39
import Erdos23Certificate103R1H8CoreAutomorphisms32

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK39 : autos39 = prunedRoots (matrix 6 0xd70) (matrix 6 0xd70) := by
  exact Erdos23Certificate103R1H8Core.autosOK35

end Erdos23Certificate90H8Core

