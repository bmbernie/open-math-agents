import Erdos23Certificate90H8CoreTree51RankDef

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRankWindow51_256 : (List.range 64).all
    (fun i => treeRankCheck51 (i+256)) = true := by decide +kernel

end Erdos23Certificate90H8Core
