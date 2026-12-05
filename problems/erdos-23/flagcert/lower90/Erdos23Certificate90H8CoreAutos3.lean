import Erdos23Certificate90H8CoreLeaf3
import Erdos23Certificate103R1H8CoreAutomorphisms0

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK3 : autos3 = prunedRoots (matrix 5 0x4c) (matrix 5 0x4c) := by
  exact Erdos23Certificate103R1H8Core.autosOK6

end Erdos23Certificate90H8Core

