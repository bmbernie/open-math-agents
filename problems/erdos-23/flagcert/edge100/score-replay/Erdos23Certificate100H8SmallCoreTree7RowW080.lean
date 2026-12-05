import Erdos23Certificate100H8SmallCoreTree7RowDef

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRowWindow7_80 : (List.range 1).all
    (fun i => treeRowCheck7 (i+80)) = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
