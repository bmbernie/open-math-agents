import Erdos23Certificate90H8CoreLeaf35
import Erdos23Certificate103R1H8CoreAutomorphisms32

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK35 : autos35 = prunedRoots (matrix 6 0xd78) (matrix 6 0xd78) := by
  exact Erdos23Certificate103R1H8Core.autosOK36

end Erdos23Certificate90H8Core

