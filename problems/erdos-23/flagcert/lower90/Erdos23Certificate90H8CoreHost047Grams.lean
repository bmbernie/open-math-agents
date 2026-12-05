import Erdos23Certificate90H8CoreHost047GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost047GramsShards53
import Erdos23Certificate90H8CoreHost047GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number47_Grams9 :
    (symFast53 host47 tags47_3 + 0) = -97942129295482850430097973091225600 := by
  unfold symFast53
  rw [shardsOK47_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards47_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue47_53_0, shardValue47_53_1, shardValue47_53_2, shardValue47_53_3, shardValue47_53_4]
  decide +kernel

theorem number47_Grams10 :
    (symFast54 host47 tags47_3 + 0) = -248529138235365757494776180922777600 := by
  unfold symFast54
  rw [shardsOK47_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards47_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue47_54_0, shardValue47_54_1, shardValue47_54_2, shardValue47_54_3, shardValue47_54_4]
  decide +kernel

end Erdos23Certificate90H8Core
