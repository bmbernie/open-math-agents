import Erdos23Certificate100H8SmallCoreTree4Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck4 (i : Nat) : Bool := decide (treeRanks4 i = (ranks4[i]?.getD 177))

end Erdos23Certificate100H8SmallCore
