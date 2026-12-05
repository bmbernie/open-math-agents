import Erdos23Certificate90H8CoreLeaf40
import Erdos23Certificate103R1H8CoreAutomorphisms8

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK40 : autos40 = prunedRoots (matrix 6 0x3) (matrix 6 0x3) := by
  exact Erdos23Certificate103R1H8Core.autosOK9

end Erdos23Certificate90H8Core

