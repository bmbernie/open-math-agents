import Erdos23Certificate100H8SmallCoreTree10RowDef

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRowWindow10_32 : (List.range 8).all
    (fun i => treeRowCheck10 (i+32)) = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
