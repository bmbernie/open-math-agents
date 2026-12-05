import Erdos23Certificate90H8CoreLeaf9
import Erdos23Certificate103R1H8CoreAutomorphisms8

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK9 : autos9 = prunedRoots (matrix 6 0x4b) (matrix 6 0x4b) := by
  exact Erdos23Certificate103R1H8Core.autosOK11

end Erdos23Certificate90H8Core

