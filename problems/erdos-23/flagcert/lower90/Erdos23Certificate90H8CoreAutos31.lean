import Erdos23Certificate90H8CoreLeaf31
import Erdos23Certificate103R1H8CoreAutomorphisms24

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK31 : autos31 = prunedRoots (matrix 6 0xce2) (matrix 6 0xce2) := by
  exact Erdos23Certificate103R1H8Core.autosOK31

end Erdos23Certificate90H8Core

