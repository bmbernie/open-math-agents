import Erdos23Certificate90H8CoreLeaf32
import Erdos23Certificate103R1H8CoreAutomorphisms32

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK32 : autos32 = prunedRoots (matrix 6 0xce6) (matrix 6 0xce6) := by
  exact Erdos23Certificate103R1H8Core.autosOK32

end Erdos23Certificate90H8Core

