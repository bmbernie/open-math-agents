import Erdos23Certificate101To102H8CoreTree34RankDef

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRankWindow34_0 : (List.range 64).all
    (fun i => treeRankCheck34 (i+0)) = true := by decide +kernel

end Erdos23Certificate101To102H8Core
