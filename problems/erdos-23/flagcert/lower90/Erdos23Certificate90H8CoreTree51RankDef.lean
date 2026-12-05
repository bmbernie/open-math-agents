import Erdos23Certificate90H8CoreTree51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck51 (i : Nat) : Bool := decide (treeRanks51 i = (ranks51[i]?.getD 177))

end Erdos23Certificate90H8Core
