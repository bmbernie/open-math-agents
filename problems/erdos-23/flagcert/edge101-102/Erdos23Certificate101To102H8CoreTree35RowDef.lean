import Erdos23Certificate101To102H8CoreTree35Data

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRowCheck35 (i : Nat) : Bool := decide (treeRows35 i = (packed35[i]?.getD 0))

end Erdos23Certificate101To102H8Core
