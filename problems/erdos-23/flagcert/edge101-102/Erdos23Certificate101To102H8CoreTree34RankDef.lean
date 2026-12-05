import Erdos23Certificate101To102H8CoreTree34Data

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck34 (i : Nat) : Bool := decide (treeRanks34 i = (ranks34[i]?.getD 32))

end Erdos23Certificate101To102H8Core
