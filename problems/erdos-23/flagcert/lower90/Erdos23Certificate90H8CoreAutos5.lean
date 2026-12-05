import Erdos23Certificate90H8CoreLeaf5
import Erdos23Certificate103R1H8CoreAutomorphisms48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK5 : autos5 = prunedRoots (matrix 5 0x56) (matrix 5 0x56) := by
  exact Erdos23Certificate103R1H8Core.autosOK48

end Erdos23Certificate90H8Core

