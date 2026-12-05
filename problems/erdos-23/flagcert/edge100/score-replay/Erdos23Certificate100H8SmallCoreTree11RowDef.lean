import Erdos23Certificate100H8SmallCoreTree11Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRowCheck11 (i : Nat) : Bool := decide (treeRows11 i = (packed11[i]?.getD 0))

end Erdos23Certificate100H8SmallCore
