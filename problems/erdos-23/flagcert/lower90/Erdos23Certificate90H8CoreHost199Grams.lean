import Erdos23Certificate90H8CoreHost199GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost199GramsShards53
import Erdos23Certificate90H8CoreHost199GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number199_Grams9 :
    (symFast53 host199 tags199_3 + 0) = 470622026181356185857866560764518400 := by
  unfold symFast53
  rw [shardsOK199_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards199_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue199_53_0, shardValue199_53_1, shardValue199_53_2, shardValue199_53_3, shardValue199_53_4, shardValue199_53_5]
  decide +kernel

theorem number199_Grams10 :
    (symFast54 host199 tags199_3 + 0) = -228974364394702757778611738227507200 := by
  unfold symFast54
  rw [shardsOK199_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards199_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue199_54_0, shardValue199_54_1, shardValue199_54_2, shardValue199_54_3, shardValue199_54_4]
  decide +kernel

end Erdos23Certificate90H8Core
