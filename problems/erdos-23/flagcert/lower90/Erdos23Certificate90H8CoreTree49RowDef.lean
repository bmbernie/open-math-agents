import Erdos23Certificate90H8CoreTree49Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRowCheck49 (i : Nat) : Bool := decide (treeRows49 i = (packed49[i]?.getD 0))

end Erdos23Certificate90H8Core
