import Erdos23Certificate90H8CoreBoost41Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 17000

open Erd23Core

theorem boostOK41_2 : checkMemoTree halfCoeff41 boostChunk41_2 = true := by
  decide +kernel

end Erdos23Certificate90H8Core
