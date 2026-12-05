import Erdos23Certificate100H8SmallCoreTree4Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRowCheck4 (i : Nat) : Bool := decide (treeRows4 i = (packed4[i]?.getD 0))

end Erdos23Certificate100H8SmallCore
