import Erdos23Certificate101To102H8CoreTree35RowDef

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRowWindow35_16 : (List.range 8).all
    (fun i => treeRowCheck35 (i+16)) = true := by decide +kernel

end Erdos23Certificate101To102H8Core
