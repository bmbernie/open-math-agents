import Erdos23Certificate100H8SmallCoreTree11RowDef

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRowWindow11_16 : (List.range 8).all
    (fun i => treeRowCheck11 (i+16)) = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
