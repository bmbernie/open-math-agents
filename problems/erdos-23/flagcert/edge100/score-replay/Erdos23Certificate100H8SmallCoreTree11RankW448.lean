import Erdos23Certificate100H8SmallCoreTree11RankDef

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRankWindow11_448 : (List.range 64).all
    (fun i => treeRankCheck11 (i+448)) = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
