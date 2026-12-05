import Erdos23Certificate100H8SmallCoreTree6Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck6 (i : Nat) : Bool := decide (treeRanks6 i = (ranks6[i]?.getD 110))

end Erdos23Certificate100H8SmallCore
