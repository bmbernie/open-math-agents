import Erdos23Certificate90H8CoreLeaf22
import Erdos23Certificate103R1H8CoreAutomorphisms16

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK22 : autos22 = prunedRoots (matrix 6 0x45e) (matrix 6 0x45e) := by
  exact Erdos23Certificate103R1H8Core.autosOK20

end Erdos23Certificate90H8Core

