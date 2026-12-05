import Erdos23Certificate90H8CoreTree46RowDef

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRowWindow46_80 : (List.range 1).all
    (fun i => treeRowCheck46 (i+80)) = true := by decide +kernel

end Erdos23Certificate90H8Core
