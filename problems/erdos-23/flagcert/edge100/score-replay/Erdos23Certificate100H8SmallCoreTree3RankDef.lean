import Erdos23Certificate100H8SmallCoreTree3Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck3 (i : Nat) : Bool := decide (treeRanks3 i = (ranks3[i]?.getD 24))

end Erdos23Certificate100H8SmallCore
