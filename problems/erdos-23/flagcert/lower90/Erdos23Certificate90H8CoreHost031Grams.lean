import Erdos23Certificate90H8CoreHost031GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost031GramsShards51
import Erdos23Certificate90H8CoreHost031GramsShards53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number31_Grams8 :
    (treeFast51 host31 tags31_4 + 0) = -1653750696661227453067327887103180800 := by
  unfold treeFast51
  rw [shardsOK31_51, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards31_51, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue31_51_0, shardValue31_51_1, shardValue31_51_2, shardValue31_51_3, shardValue31_51_4]
  decide +kernel

theorem number31_Grams9 :
    (symFast53 host31 tags31_3 + 0) = 252137101354400219356457984643379200 := by
  unfold symFast53
  rw [shardsOK31_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards31_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue31_53_0, shardValue31_53_1, shardValue31_53_2, shardValue31_53_3, shardValue31_53_4, shardValue31_53_5, shardValue31_53_6, shardValue31_53_7, shardValue31_53_8]
  decide +kernel

end Erdos23Certificate90H8Core
