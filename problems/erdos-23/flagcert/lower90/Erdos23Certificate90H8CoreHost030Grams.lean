import Erdos23Certificate90H8CoreHost030GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost030GramsShards51
import Erdos23Certificate90H8CoreHost030GramsShards53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number30_Grams8 :
    (treeFast51 host30 tags30_4 + 0) = -610276552217033388839937645777100800 := by
  unfold treeFast51
  rw [shardsOK30_51, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards30_51, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue30_51_0, shardValue30_51_1, shardValue30_51_2, shardValue30_51_3, shardValue30_51_4]
  decide +kernel

theorem number30_Grams9 :
    (symFast53 host30 tags30_3 + 0) = -133480799304302825335310343307776000 := by
  unfold symFast53
  rw [shardsOK30_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards30_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue30_53_0, shardValue30_53_1, shardValue30_53_2, shardValue30_53_3, shardValue30_53_4, shardValue30_53_5, shardValue30_53_6, shardValue30_53_7, shardValue30_53_8]
  decide +kernel

end Erdos23Certificate90H8Core
