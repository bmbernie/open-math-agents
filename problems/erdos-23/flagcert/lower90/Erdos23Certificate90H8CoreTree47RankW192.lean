import Erdos23Certificate90H8CoreTree47RankDef

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRankWindow47_192 : (List.range 64).all
    (fun i => treeRankCheck47 (i+192)) = true := by decide +kernel

end Erdos23Certificate90H8Core
