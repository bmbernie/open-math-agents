import Erdos23Certificate90H8CoreLeaf42
import Erdos23Certificate103R1H8CoreAutomorphisms8

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK42 : autos42 = prunedRoots (matrix 6 0x4d) (matrix 6 0x4d) := by
  exact Erdos23Certificate103R1H8Core.autosOK14

end Erdos23Certificate90H8Core

