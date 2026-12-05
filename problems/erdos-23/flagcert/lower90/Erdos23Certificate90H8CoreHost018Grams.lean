import Erdos23Certificate90H8CoreHost018GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost018GramsShards48
import Erdos23Certificate90H8CoreHost018GramsShards49
import Erdos23Certificate90H8CoreHost018GramsShards50

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number18_Grams5 :
    (symFast48 host18 tags18_3 + 0) = 71399222801965216393380533593497600 := by
  unfold symFast48
  rw [shardsOK18_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards18_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue18_48_0]
  decide +kernel

theorem number18_Grams6 :
    (treeFast49 host18 tags18_4 + 0) = -125959905539329815025013775728885760 := by
  unfold treeFast49
  rw [shardsOK18_49, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards18_49, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue18_49_0, shardValue18_49_1, shardValue18_49_2, shardValue18_49_3]
  decide +kernel

theorem number18_Grams7 :
    (treeFast50 host18 tags18_4 + 0) = 330638569636556746738400278349168640 := by
  unfold treeFast50
  rw [shardsOK18_50, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards18_50, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue18_50_0]
  decide +kernel

end Erdos23Certificate90H8Core
