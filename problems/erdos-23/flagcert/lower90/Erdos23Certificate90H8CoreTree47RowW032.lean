import Erdos23Certificate90H8CoreTree47RowDef

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRowWindow47_32 : (List.range 8).all
    (fun i => treeRowCheck47 (i+32)) = true := by decide +kernel

end Erdos23Certificate90H8Core
