import Erdos23Certificate100H8SmallCoreTree11RowDef

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRowWindow11_40 : (List.range 6).all
    (fun i => treeRowCheck11 (i+40)) = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
