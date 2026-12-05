import Erdos23Certificate90H8CoreLeaf28
import Erdos23Certificate103R1H8CoreAutomorphisms24

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK28 : autos28 = prunedRoots (matrix 6 0x4ec) (matrix 6 0x4ec) := by
  exact Erdos23Certificate103R1H8Core.autosOK28

end Erdos23Certificate90H8Core

