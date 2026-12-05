import Erdos23Certificate90H8CoreLeaf25
import Erdos23Certificate103R1H8CoreAutomorphisms24

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK25 : autos25 = prunedRoots (matrix 6 0x4de) (matrix 6 0x4de) := by
  exact Erdos23Certificate103R1H8Core.autosOK25

end Erdos23Certificate90H8Core

