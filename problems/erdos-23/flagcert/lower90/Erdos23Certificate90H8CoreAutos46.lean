import Erdos23Certificate90H8CoreLeaf46
import Erdos23Certificate103R1H8CoreAutomorphisms0

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK46 : autos46 = prunedRoots (matrix 4 0x3) (matrix 4 0x3) := by
  exact Erdos23Certificate103R1H8Core.autosOK1

end Erdos23Certificate90H8Core

