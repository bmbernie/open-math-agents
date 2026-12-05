import Erdos23Certificate100H8SmallCoreTree2Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRowCheck2 (i : Nat) : Bool := decide (treeRows2 i = (packed2[i]?.getD 0))

end Erdos23Certificate100H8SmallCore
