import Erdos23Certificate100H8SmallCoreTree7Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck7 (i : Nat) : Bool := decide (treeRanks7 i = (ranks7[i]?.getD 81))

end Erdos23Certificate100H8SmallCore
