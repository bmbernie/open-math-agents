import Erdos23Certificate90H8CoreBoost47Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 17000

open Erd23Core

theorem boostOK47_13 : checkMemoTree halfCoeff47 boostChunk47_13 = true := by
  decide +kernel

end Erdos23Certificate90H8Core
