import Erdos23Certificate90H8CoreTree49Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck49 (i : Nat) : Bool := decide (treeRanks49 i = (ranks49[i]?.getD 110))

end Erdos23Certificate90H8Core
