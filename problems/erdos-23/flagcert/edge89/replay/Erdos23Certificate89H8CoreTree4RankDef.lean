import Erdos23Certificate89H8CoreTree4Data

namespace Erdos23Certificate89H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck4 (i : Nat) : Bool := decide (treeRanks4 i = (ranks4[i]?.getD 177))

end Erdos23Certificate89H8Core
