import Erdos23Certificate100H8SmallCoreTree1Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck1 (i : Nat) : Bool := decide (treeRanks1 i = (ranks1[i]?.getD 50))

end Erdos23Certificate100H8SmallCore
