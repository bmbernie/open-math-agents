import Erdos23Certificate100H8SmallCoreTree8Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRowCheck8 (i : Nat) : Bool := decide (treeRows8 i = (packed8[i]?.getD 0))

end Erdos23Certificate100H8SmallCore
