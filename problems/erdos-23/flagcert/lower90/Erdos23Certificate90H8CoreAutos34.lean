import Erdos23Certificate90H8CoreLeaf34
import Erdos23Certificate103R1H8CoreAutomorphisms32

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK34 : autos34 = prunedRoots (matrix 6 0xcec) (matrix 6 0xcec) := by
  exact Erdos23Certificate103R1H8Core.autosOK34

end Erdos23Certificate90H8Core

