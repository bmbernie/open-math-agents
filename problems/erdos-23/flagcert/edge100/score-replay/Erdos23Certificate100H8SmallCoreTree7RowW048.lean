import Erdos23Certificate100H8SmallCoreTree7RowDef

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRowWindow7_48 : (List.range 8).all
    (fun i => treeRowCheck7 (i+48)) = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
