import Erdos23Certificate100H8SmallCoreTree7Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRowCheck7 (i : Nat) : Bool := decide (treeRows7 i = (packed7[i]?.getD 0))

end Erdos23Certificate100H8SmallCore
