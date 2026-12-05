import Erdos23Certificate90H8CoreTree38Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck38 (i : Nat) : Bool := decide (treeRanks38 i = (ranks38[i]?.getD 46))

end Erdos23Certificate90H8Core
