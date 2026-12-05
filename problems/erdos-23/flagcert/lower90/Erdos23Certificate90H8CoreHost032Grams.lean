import Erdos23Certificate90H8CoreHost032GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost032GramsShards51
import Erdos23Certificate90H8CoreHost032GramsShards53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number32_Grams8 :
    (treeFast51 host32 tags32_4 + 0) = -2173603275845954117174036109207121920 := by
  unfold treeFast51
  rw [shardsOK32_51, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards32_51, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue32_51_0, shardValue32_51_1, shardValue32_51_2, shardValue32_51_3]
  decide +kernel

theorem number32_Grams9 :
    (symFast53 host32 tags32_3 + 0) = 646325298342053197362694689096499200 := by
  unfold symFast53
  rw [shardsOK32_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards32_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue32_53_0, shardValue32_53_1, shardValue32_53_2, shardValue32_53_3, shardValue32_53_4, shardValue32_53_5, shardValue32_53_6, shardValue32_53_7]
  decide +kernel

end Erdos23Certificate90H8Core
