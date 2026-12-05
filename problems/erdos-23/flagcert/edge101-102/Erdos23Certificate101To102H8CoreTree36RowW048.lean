import Erdos23Certificate101To102H8CoreTree36RowDef

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRowWindow36_48 : (List.range 8).all
    (fun i => treeRowCheck36 (i+48)) = true := by decide +kernel

end Erdos23Certificate101To102H8Core
