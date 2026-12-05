import Erdos23Certificate90H8CoreLeaf23
import Erdos23Certificate103R1H8CoreAutomorphisms40

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK23 : autos23 = prunedRoots (matrix 6 0x4a0) (matrix 6 0x4a0) := by
  exact Erdos23Certificate103R1H8Core.autosOK43

end Erdos23Certificate90H8Core

