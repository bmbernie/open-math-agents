import Erdos23Certificate90H8CoreHost036GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost036GramsShards51
import Erdos23Certificate90H8CoreHost036GramsShards53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number36_Grams8 :
    (treeFast51 host36 tags36_4 + 0) = 735497689682710338570188712225331200 := by
  unfold treeFast51
  rw [shardsOK36_51, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards36_51, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue36_51_0, shardValue36_51_1, shardValue36_51_2]
  decide +kernel

theorem number36_Grams9 :
    (symFast53 host36 tags36_3 + 0) = 137918671770626372606501070950400000 := by
  unfold symFast53
  rw [shardsOK36_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards36_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue36_53_0, shardValue36_53_1, shardValue36_53_2, shardValue36_53_3, shardValue36_53_4, shardValue36_53_5]
  decide +kernel

end Erdos23Certificate90H8Core
