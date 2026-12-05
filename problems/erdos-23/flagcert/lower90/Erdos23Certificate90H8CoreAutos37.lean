import Erdos23Certificate90H8CoreLeaf37
import Erdos23Certificate103R1H8CoreAutomorphisms40

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core
theorem autOK37 : autos37 = prunedRoots (matrix 6 0x1df8) (matrix 6 0x1df8) := by
  exact Erdos23Certificate103R1H8Core.autosOK45

end Erdos23Certificate90H8Core

