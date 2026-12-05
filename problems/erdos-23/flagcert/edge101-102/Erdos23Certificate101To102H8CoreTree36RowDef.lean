import Erdos23Certificate101To102H8CoreTree36Data

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRowCheck36 (i : Nat) : Bool := decide (treeRows36 i = (packed36[i]?.getD 0))

end Erdos23Certificate101To102H8Core
