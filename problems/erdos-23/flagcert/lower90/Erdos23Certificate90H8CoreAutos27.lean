import Erdos23Certificate90H8CoreLeaf27
import Erdos23Certificate103R1H8CoreAutomorphisms24

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK27 : autos27 = prunedRoots (matrix 6 0xec) (matrix 6 0xec) := by
  exact Erdos23Certificate103R1H8Core.autosOK27

end Erdos23Certificate90H8Core

