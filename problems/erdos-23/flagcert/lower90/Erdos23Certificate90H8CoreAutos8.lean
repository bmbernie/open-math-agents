import Erdos23Certificate90H8CoreLeaf8
import Erdos23Certificate103R1H8CoreAutomorphisms8

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK8 : autos8 = prunedRoots (matrix 6 0xb) (matrix 6 0xb) := by
  exact Erdos23Certificate103R1H8Core.autosOK10

end Erdos23Certificate90H8Core

