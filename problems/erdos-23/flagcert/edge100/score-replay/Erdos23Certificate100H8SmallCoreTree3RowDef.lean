import Erdos23Certificate100H8SmallCoreTree3Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRowCheck3 (i : Nat) : Bool := decide (treeRows3 i = (packed3[i]?.getD 0))

end Erdos23Certificate100H8SmallCore
