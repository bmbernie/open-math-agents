import Erdos23Certificate89H8CoreTree4Data

namespace Erdos23Certificate89H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRowCheck4 (i : Nat) : Bool := decide (treeRows4 i = (packed4[i]?.getD 0))

end Erdos23Certificate89H8Core
