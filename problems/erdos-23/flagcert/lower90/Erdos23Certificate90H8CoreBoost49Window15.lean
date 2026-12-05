import Erdos23Certificate90H8CoreBoost49Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 17000

open Erd23Core

theorem boostOK49_15 : checkMemoTree halfCoeff49 boostChunk49_15 = true := by
  decide +kernel

end Erdos23Certificate90H8Core
