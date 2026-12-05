import Erdos23Certificate90H8CoreLeaf4
import Erdos23Certificate103R1H8CoreAutomorphisms40

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK4 : autos4 = prunedRoots (matrix 5 0x4d) (matrix 5 0x4d) := by
  exact Erdos23Certificate103R1H8Core.autosOK47

end Erdos23Certificate90H8Core

