import Erdos23Certificate100H8SmallCoreTree1Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRowCheck1 (i : Nat) : Bool := decide (treeRows1 i = (packed1[i]?.getD 0))

end Erdos23Certificate100H8SmallCore
