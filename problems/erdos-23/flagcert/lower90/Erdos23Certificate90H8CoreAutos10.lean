import Erdos23Certificate90H8CoreLeaf10
import Erdos23Certificate103R1H8CoreAutomorphisms40

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK10 : autos10 = prunedRoots (matrix 6 0x44b) (matrix 6 0x44b) := by
  exact Erdos23Certificate103R1H8Core.autosOK44

end Erdos23Certificate90H8Core

