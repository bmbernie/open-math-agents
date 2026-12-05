import Erdos23Certificate101To102H8CoreTree36RankDef

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRankWindow36_448 : (List.range 64).all
    (fun i => treeRankCheck36 (i+448)) = true := by decide +kernel

end Erdos23Certificate101To102H8Core
