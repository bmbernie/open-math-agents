import Erdos23Certificate100H8SmallCoreTree11Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck11 (i : Nat) : Bool := decide (treeRanks11 i = (ranks11[i]?.getD 46))

end Erdos23Certificate100H8SmallCore
