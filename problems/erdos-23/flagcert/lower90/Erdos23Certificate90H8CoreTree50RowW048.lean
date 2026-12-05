import Erdos23Certificate90H8CoreTree50RowDef

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRowWindow50_48 : (List.range 8).all
    (fun i => treeRowCheck50 (i+48)) = true := by decide +kernel

end Erdos23Certificate90H8Core
