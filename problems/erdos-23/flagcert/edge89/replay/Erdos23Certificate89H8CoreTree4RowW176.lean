import Erdos23Certificate89H8CoreTree4RowDef

namespace Erdos23Certificate89H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRowWindow4_176 : (List.range 1).all
    (fun i => treeRowCheck4 (i+176)) = true := by decide +kernel

end Erdos23Certificate89H8Core
