import Erdos23Certificate90H8CoreLeaf16
import Erdos23Certificate103R1H8CoreAutomorphisms16

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK16 : autos16 = prunedRoots (matrix 6 0x56) (matrix 6 0x56) := by
  exact Erdos23Certificate103R1H8Core.autosOK16

end Erdos23Certificate90H8Core

