import Erdos23Certificate100H8SmallCoreTree10Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRowCheck10 (i : Nat) : Bool := decide (treeRows10 i = (packed10[i]?.getD 0))

end Erdos23Certificate100H8SmallCore
