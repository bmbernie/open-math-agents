import Erdos23Certificate90H8CoreLeaf24
import Erdos23Certificate103R1H8CoreAutomorphisms24

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK24 : autos24 = prunedRoots (matrix 6 0xde) (matrix 6 0xde) := by
  exact Erdos23Certificate103R1H8Core.autosOK24

end Erdos23Certificate90H8Core

