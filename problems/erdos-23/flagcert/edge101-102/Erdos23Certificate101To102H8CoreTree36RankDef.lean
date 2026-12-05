import Erdos23Certificate101To102H8CoreTree36Data

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRankCheck36 (i : Nat) : Bool := decide (treeRanks36 i = (ranks36[i]?.getD 57))

end Erdos23Certificate101To102H8Core
