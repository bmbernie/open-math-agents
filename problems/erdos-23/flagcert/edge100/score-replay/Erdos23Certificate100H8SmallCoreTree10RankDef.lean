import Erdos23Certificate100H8SmallCoreTree10Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck10 (i : Nat) : Bool := decide (treeRanks10 i = (ranks10[i]?.getD 57))

end Erdos23Certificate100H8SmallCore
