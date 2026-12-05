import Erdos23Certificate90H8CoreHost381GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost381GramsShards44
import Erdos23Certificate90H8CoreHost381GramsShards48
import Erdos23Certificate90H8CoreHost381GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number381_Grams2 :
    (symFast44 host381 tags381_2 + 0) = 76325718550099202840749646949580800 := by
  unfold symFast44
  rw [shardsOK381_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards381_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue381_44_0, shardValue381_44_1, shardValue381_44_2, shardValue381_44_3]
  decide +kernel

theorem number381_Grams5 :
    (symFast48 host381 tags381_3 + 0) = 232915364150212610037583091001907200 := by
  unfold symFast48
  rw [shardsOK381_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards381_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue381_48_0, shardValue381_48_1, shardValue381_48_2, shardValue381_48_3, shardValue381_48_4]
  decide +kernel

theorem number381_Grams10 :
    (symFast54 host381 tags381_3 + 0) = 530334075163122392908460755422412800 := by
  unfold symFast54
  rw [shardsOK381_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards381_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue381_54_0, shardValue381_54_1, shardValue381_54_2, shardValue381_54_3, shardValue381_54_4]
  decide +kernel

end Erdos23Certificate90H8Core
