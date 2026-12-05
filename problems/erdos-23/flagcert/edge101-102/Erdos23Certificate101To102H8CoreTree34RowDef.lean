import Erdos23Certificate101To102H8CoreTree34Data

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def treeRowCheck34 (i : Nat) : Bool := decide (treeRows34 i = (packed34[i]?.getD 0))

end Erdos23Certificate101To102H8Core
