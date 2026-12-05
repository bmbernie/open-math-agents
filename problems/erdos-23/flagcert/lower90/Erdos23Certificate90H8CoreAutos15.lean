import Erdos23Certificate90H8CoreLeaf15
import Erdos23Certificate103R1H8CoreAutomorphisms8

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK15 : autos15 = prunedRoots (matrix 6 0x44d) (matrix 6 0x44d) := by
  exact Erdos23Certificate103R1H8Core.autosOK15

end Erdos23Certificate90H8Core

