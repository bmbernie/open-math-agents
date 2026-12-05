import Erdos23Certificate100H8SmallCoreTree8Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck8 (i : Nat) : Bool := decide (treeRanks8 i = (ranks8[i]?.getD 67))

end Erdos23Certificate100H8SmallCore
