import Erdos23Certificate101To102H8CoreTree35Data

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck35 (i : Nat) : Bool := decide (treeRanks35 i = (ranks35[i]?.getD 24))

end Erdos23Certificate101To102H8Core
