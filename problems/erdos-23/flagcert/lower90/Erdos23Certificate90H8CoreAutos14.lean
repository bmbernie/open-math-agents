import Erdos23Certificate90H8CoreLeaf14
import Erdos23Certificate103R1H8CoreAutomorphisms8

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK14 : autos14 = prunedRoots (matrix 6 0xd) (matrix 6 0xd) := by
  exact Erdos23Certificate103R1H8Core.autosOK13

end Erdos23Certificate90H8Core

