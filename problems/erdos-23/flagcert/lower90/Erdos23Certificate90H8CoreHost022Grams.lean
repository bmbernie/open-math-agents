import Erdos23Certificate90H8CoreHost022GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost022GramsShards51
import Erdos23Certificate90H8CoreHost022GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number22_Grams8 :
    (fast51 host22 tags22_4 + 0) = 109860009454919353067096464376524800 := by
  unfold fast51
  rw [shardsOK22_51, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards22_51, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue22_51_0, shardValue22_51_1]
  decide +kernel

theorem number22_Grams10 :
    (symFast54 host22 tags22_3 + 0) = -210534904985974670652304175647948800 := by
  unfold symFast54
  rw [shardsOK22_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards22_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue22_54_0, shardValue22_54_1, shardValue22_54_2, shardValue22_54_3, shardValue22_54_4, shardValue22_54_5]
  decide +kernel

end Erdos23Certificate90H8Core
