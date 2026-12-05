import Erdos23Certificate90H8CoreBoost38Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 17000

open Erd23Core

theorem boostOK38_0 : checkMemoTree halfCoeff38 boostChunk38_0 = true := by
  decide +kernel

end Erdos23Certificate90H8Core
