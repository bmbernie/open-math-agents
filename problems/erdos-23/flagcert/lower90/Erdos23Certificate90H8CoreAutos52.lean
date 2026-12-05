import Erdos23Certificate90H8CoreLeaf52
import Erdos23Certificate103R1H8CoreAutomorphisms16

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK52 : autos52 = prunedRoots (matrix 6 0x4a1) (matrix 6 0x4a1) := by
  exact Erdos23Certificate103R1H8Core.autosOK21

end Erdos23Certificate90H8Core

