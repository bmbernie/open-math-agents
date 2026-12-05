import Erdos23Certificate90H8CoreLeaf12
import Erdos23Certificate103R1H8CoreAutomorphisms8

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK12 : autos12 = prunedRoots (matrix 6 0x4c) (matrix 6 0x4c) := by
  exact Erdos23Certificate103R1H8Core.autosOK12

end Erdos23Certificate90H8Core

