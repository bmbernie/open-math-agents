import Erdos23Certificate90H8CoreTree49RowDef

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRowWindow49_104 : (List.range 6).all
    (fun i => treeRowCheck49 (i+104)) = true := by decide +kernel

end Erdos23Certificate90H8Core
