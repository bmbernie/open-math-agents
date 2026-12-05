import Erdos23Certificate90H8CoreHost401GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost401GramsShards44
import Erdos23Certificate90H8CoreHost401GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number401_Grams2 :
    (symFast44 host401 tags401_2 + 0) = 22487508703967082422338302802329600 := by
  unfold symFast44
  rw [shardsOK401_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards401_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue401_44_0, shardValue401_44_1, shardValue401_44_2, shardValue401_44_3, shardValue401_44_4]
  decide +kernel

theorem number401_Grams5 :
    (symFast48 host401 tags401_3 + 0) = -176348302320910011865823997898905600 := by
  unfold symFast48
  rw [shardsOK401_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards401_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue401_48_0, shardValue401_48_1, shardValue401_48_2, shardValue401_48_3, shardValue401_48_4, shardValue401_48_5, shardValue401_48_6]
  decide +kernel

end Erdos23Certificate90H8Core
