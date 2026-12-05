import Erdos23Certificate90H8CoreTree41Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck41 (i : Nat) : Bool := decide (treeRanks41 i = (ranks41[i]?.getD 70))

end Erdos23Certificate90H8Core
