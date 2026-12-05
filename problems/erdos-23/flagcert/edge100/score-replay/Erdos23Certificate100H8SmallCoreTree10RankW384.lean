import Erdos23Certificate100H8SmallCoreTree10RankDef

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRankWindow10_384 : (List.range 64).all
    (fun i => treeRankCheck10 (i+384)) = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
