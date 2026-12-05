import Erdos23Certificate100H8SmallCoreTree9Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck9 (i : Nat) : Bool := decide (treeRanks9 i = (ranks9[i]?.getD 70))

end Erdos23Certificate100H8SmallCore
