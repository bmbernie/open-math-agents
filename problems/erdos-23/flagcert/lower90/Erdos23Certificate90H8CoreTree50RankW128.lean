import Erdos23Certificate90H8CoreTree50RankDef

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem treeRankWindow50_128 : (List.range 64).all
    (fun i => treeRankCheck50 (i+128)) = true := by decide +kernel

end Erdos23Certificate90H8Core
