import Erdos23Certificate90H8CoreTree49RowDef

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRowWindow49_88 : (List.range 8).all
    (fun i => treeRowCheck49 (i+88)) = true := by decide +kernel

end Erdos23Certificate90H8Core
