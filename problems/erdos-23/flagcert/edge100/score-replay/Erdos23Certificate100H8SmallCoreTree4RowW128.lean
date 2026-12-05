import Erdos23Certificate100H8SmallCoreTree4RowDef

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRowWindow4_128 : (List.range 8).all
    (fun i => treeRowCheck4 (i+128)) = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
