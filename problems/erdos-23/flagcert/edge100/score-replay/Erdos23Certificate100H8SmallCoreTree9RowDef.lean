import Erdos23Certificate100H8SmallCoreTree9Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRowCheck9 (i : Nat) : Bool := decide (treeRows9 i = (packed9[i]?.getD 0))

end Erdos23Certificate100H8SmallCore
