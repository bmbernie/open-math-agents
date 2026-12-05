import Erdos23Certificate90H8CoreTree47Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck47 (i : Nat) : Bool := decide (treeRanks47 i = (ranks47[i]?.getD 67))

end Erdos23Certificate90H8Core
