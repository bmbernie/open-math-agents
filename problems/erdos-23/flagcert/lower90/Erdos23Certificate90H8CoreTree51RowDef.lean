import Erdos23Certificate90H8CoreTree51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRowCheck51 (i : Nat) : Bool := decide (treeRows51 i = (packed51[i]?.getD 0))

end Erdos23Certificate90H8Core
