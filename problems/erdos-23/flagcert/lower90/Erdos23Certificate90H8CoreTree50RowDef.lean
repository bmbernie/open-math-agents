import Erdos23Certificate90H8CoreTree50Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRowCheck50 (i : Nat) : Bool := decide (treeRows50 i = (packed50[i]?.getD 0))

end Erdos23Certificate90H8Core
