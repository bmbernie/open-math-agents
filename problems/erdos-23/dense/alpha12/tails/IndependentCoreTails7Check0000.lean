import IndependentCoreTails7Data

namespace IndependentCoreTails7
open Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked0000 : tailMovesValid 7 (by decide) window0000 = true := by
  decide +kernel

end IndependentCoreTails7
