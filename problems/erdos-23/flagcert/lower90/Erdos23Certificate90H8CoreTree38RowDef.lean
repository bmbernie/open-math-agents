import Erdos23Certificate90H8CoreTree38Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRowCheck38 (i : Nat) : Bool := decide (treeRows38 i = (packed38[i]?.getD 0))

end Erdos23Certificate90H8Core
