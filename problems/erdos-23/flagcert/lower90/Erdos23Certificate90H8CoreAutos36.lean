import Erdos23Certificate90H8CoreLeaf36
import Erdos23Certificate103R1H8CoreAutomorphisms32

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK36 : autos36 = prunedRoots (matrix 6 0xdf8) (matrix 6 0xdf8) := by
  exact Erdos23Certificate103R1H8Core.autosOK37

end Erdos23Certificate90H8Core

