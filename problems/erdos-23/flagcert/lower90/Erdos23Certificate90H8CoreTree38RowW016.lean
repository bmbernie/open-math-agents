import Erdos23Certificate90H8CoreTree38RowDef

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRowWindow38_16 : (List.range 8).all
    (fun i => treeRowCheck38 (i+16)) = true := by decide +kernel

end Erdos23Certificate90H8Core
