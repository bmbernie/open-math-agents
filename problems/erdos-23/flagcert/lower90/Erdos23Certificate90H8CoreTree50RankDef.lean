import Erdos23Certificate90H8CoreTree50Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck50 (i : Nat) : Bool := decide (treeRanks50 i = (ranks50[i]?.getD 57))

end Erdos23Certificate90H8Core
