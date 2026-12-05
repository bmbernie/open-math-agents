import Erdos23Certificate101To102H8CoreTree34RowDef

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRowWindow34_16 : (List.range 8).all
    (fun i => treeRowCheck34 (i+16)) = true := by decide +kernel

end Erdos23Certificate101To102H8Core
