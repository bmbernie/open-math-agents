import Erdos23Certificate100H8SmallCoreTree8RowDef

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRowWindow8_64 : (List.range 3).all
    (fun i => treeRowCheck8 (i+64)) = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
