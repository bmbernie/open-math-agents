import Erdos23Certificate90H8CoreTree51RowDef

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRowWindow51_168 : (List.range 8).all
    (fun i => treeRowCheck51 (i+168)) = true := by decide +kernel

end Erdos23Certificate90H8Core
