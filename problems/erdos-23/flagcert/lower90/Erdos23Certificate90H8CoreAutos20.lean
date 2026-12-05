import Erdos23Certificate90H8CoreLeaf20
import Erdos23Certificate103R1H8CoreAutomorphisms40

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK20 : autos20 = prunedRoots (matrix 6 0x456) (matrix 6 0x456) := by
  exact Erdos23Certificate103R1H8Core.autosOK42

end Erdos23Certificate90H8Core

