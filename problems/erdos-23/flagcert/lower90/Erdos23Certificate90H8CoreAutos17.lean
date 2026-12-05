import Erdos23Certificate90H8CoreLeaf17
import Erdos23Certificate103R1H8CoreAutomorphisms40

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK17 : autos17 = prunedRoots (matrix 6 0x1e) (matrix 6 0x1e) := by
  exact Erdos23Certificate103R1H8Core.autosOK41

end Erdos23Certificate90H8Core

