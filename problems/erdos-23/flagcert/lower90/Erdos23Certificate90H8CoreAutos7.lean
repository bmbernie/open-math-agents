import Erdos23Certificate90H8CoreLeaf7
import Erdos23Certificate103R1H8CoreAutomorphisms32

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK7 : autos7 = prunedRoots (matrix 6 0x1) (matrix 6 0x1) := by
  exact Erdos23Certificate103R1H8Core.autosOK38

end Erdos23Certificate90H8Core

