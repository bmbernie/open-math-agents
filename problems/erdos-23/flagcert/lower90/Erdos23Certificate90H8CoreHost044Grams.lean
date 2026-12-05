import Erdos23Certificate90H8CoreHost044GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost044GramsShards53
import Erdos23Certificate90H8CoreHost044GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number44_Grams9 :
    (symFast53 host44 tags44_3 + 0) = -202399910670207415240467005893171200 := by
  unfold symFast53
  rw [shardsOK44_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards44_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue44_53_0, shardValue44_53_1, shardValue44_53_2, shardValue44_53_3, shardValue44_53_4]
  decide +kernel

theorem number44_Grams10 :
    (symFast54 host44 tags44_3 + 0) = -421659939223597260623163948800409600 := by
  unfold symFast54
  rw [shardsOK44_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards44_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue44_54_0, shardValue44_54_1, shardValue44_54_2, shardValue44_54_3, shardValue44_54_4]
  decide +kernel

end Erdos23Certificate90H8Core
