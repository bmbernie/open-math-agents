import Erdos23Certificate90H8CoreTree46Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck46 (i : Nat) : Bool := decide (treeRanks46 i = (ranks46[i]?.getD 81))

end Erdos23Certificate90H8Core
