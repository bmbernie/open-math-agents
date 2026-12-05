import Erdos23Certificate90H8CoreHost193GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost193GramsShards44
import Erdos23Certificate90H8CoreHost193GramsShards48
import Erdos23Certificate90H8CoreHost193GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number193_Grams2 :
    (symFast44 host193 tags193_2 + 0) = 69063549415416165575572853479833600 := by
  unfold symFast44
  rw [shardsOK193_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards193_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue193_44_0, shardValue193_44_1, shardValue193_44_2, shardValue193_44_3]
  decide +kernel

theorem number193_Grams5 :
    (symFast48 host193 tags193_3 + 0) = 68716672770003900147995931438796800 := by
  unfold symFast48
  rw [shardsOK193_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards193_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue193_48_0, shardValue193_48_1, shardValue193_48_2, shardValue193_48_3]
  decide +kernel

theorem number193_Grams10 :
    (symFast54 host193 tags193_3 + 0) = 92196057090818226858261366148300800 := by
  unfold symFast54
  rw [shardsOK193_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards193_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue193_54_0, shardValue193_54_1, shardValue193_54_2, shardValue193_54_3, shardValue193_54_4, shardValue193_54_5]
  decide +kernel

end Erdos23Certificate90H8Core
