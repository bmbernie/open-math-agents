import Erdos23Certificate100H8SmallCoreTree2Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck2 (i : Nat) : Bool := decide (treeRanks2 i = (ranks2[i]?.getD 32))

end Erdos23Certificate100H8SmallCore
