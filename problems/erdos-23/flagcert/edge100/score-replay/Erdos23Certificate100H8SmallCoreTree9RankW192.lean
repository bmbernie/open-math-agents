import Erdos23Certificate100H8SmallCoreTree9RankDef

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRankWindow9_192 : (List.range 64).all
    (fun i => treeRankCheck9 (i+192)) = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
