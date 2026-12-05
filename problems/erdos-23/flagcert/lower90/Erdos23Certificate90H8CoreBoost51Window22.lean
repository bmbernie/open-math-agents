import Erdos23Certificate90H8CoreBoost51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 17000

open Erd23Core

theorem boostOK51_22 : checkMemoTree halfCoeff51 boostChunk51_22 = true := by
  decide +kernel

end Erdos23Certificate90H8Core
