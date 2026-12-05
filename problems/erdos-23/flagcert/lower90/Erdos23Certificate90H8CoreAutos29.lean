import Erdos23Certificate90H8CoreLeaf29
import Erdos23Certificate103R1H8CoreAutomorphisms24

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK29 : autos29 = prunedRoots (matrix 6 0x4ad) (matrix 6 0x4ad) := by
  exact Erdos23Certificate103R1H8Core.autosOK29

end Erdos23Certificate90H8Core

