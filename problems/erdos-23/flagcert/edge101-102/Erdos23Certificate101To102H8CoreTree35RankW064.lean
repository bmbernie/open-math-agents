import Erdos23Certificate101To102H8CoreTree35RankDef

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRankWindow35_64 : (List.range 64).all
    (fun i => treeRankCheck35 (i+64)) = true := by decide +kernel

end Erdos23Certificate101To102H8Core
