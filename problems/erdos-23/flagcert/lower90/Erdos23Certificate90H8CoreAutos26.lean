import Erdos23Certificate90H8CoreLeaf26
import Erdos23Certificate103R1H8CoreAutomorphisms24

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK26 : autos26 = prunedRoots (matrix 6 0x4ac) (matrix 6 0x4ac) := by
  exact Erdos23Certificate103R1H8Core.autosOK26

end Erdos23Certificate90H8Core

