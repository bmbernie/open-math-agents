import Erdos23Certificate100H8SmallCoreTree6RowDef

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRowWindow6_104 : (List.range 6).all
    (fun i => treeRowCheck6 (i+104)) = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
