import Erdos23Certificate89H8CoreTree4RankDef

namespace Erdos23Certificate89H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRankWindow4_192 : (List.range 64).all
    (fun i => treeRankCheck4 (i+192)) = true := by decide +kernel

end Erdos23Certificate89H8Core
