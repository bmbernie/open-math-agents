import Erdos23Certificate90H8CoreTree41Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRowCheck41 (i : Nat) : Bool := decide (treeRows41 i = (packed41[i]?.getD 0))

end Erdos23Certificate90H8Core
