import Erdos23Certificate90H8CoreLeaf21
import Erdos23Certificate103R1H8CoreAutomorphisms16

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK21 : autos21 = prunedRoots (matrix 6 0x455) (matrix 6 0x455) := by
  exact Erdos23Certificate103R1H8Core.autosOK19

end Erdos23Certificate90H8Core

