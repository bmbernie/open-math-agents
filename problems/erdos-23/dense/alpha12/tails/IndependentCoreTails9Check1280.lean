import IndependentCoreTails9Data

namespace IndependentCoreTails9
open Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked1280 : tailMovesValid 9 (by decide) window1280 = true := by
  decide +kernel

end IndependentCoreTails9
