import Erdos23Certificate90H8CoreLeaf13
import Erdos23Certificate103R1H8CoreAutomorphisms40

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK13 : autos13 = prunedRoots (matrix 6 0x44c) (matrix 6 0x44c) := by
  exact Erdos23Certificate103R1H8Core.autosOK40

end Erdos23Certificate90H8Core

