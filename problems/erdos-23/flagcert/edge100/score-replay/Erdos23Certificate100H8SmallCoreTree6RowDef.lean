import Erdos23Certificate100H8SmallCoreTree6Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRowCheck6 (i : Nat) : Bool := decide (treeRows6 i = (packed6[i]?.getD 0))

end Erdos23Certificate100H8SmallCore
