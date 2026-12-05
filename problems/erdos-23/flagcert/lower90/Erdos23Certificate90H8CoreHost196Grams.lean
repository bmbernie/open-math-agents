import Erdos23Certificate90H8CoreHost196GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost196GramsShards44
import Erdos23Certificate90H8CoreHost196GramsShards48
import Erdos23Certificate90H8CoreHost196GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number196_Grams2 :
    (symFast44 host196 tags196_2 + 0) = 9877431976109837470215730918195200 := by
  unfold symFast44
  rw [shardsOK196_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards196_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue196_44_0, shardValue196_44_1, shardValue196_44_2, shardValue196_44_3]
  decide +kernel

theorem number196_Grams5 :
    (symFast48 host196 tags196_3 + 0) = 33086328609594523485936848433868800 := by
  unfold symFast48
  rw [shardsOK196_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards196_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue196_48_0, shardValue196_48_1, shardValue196_48_2, shardValue196_48_3, shardValue196_48_4]
  decide +kernel

theorem number196_Grams10 :
    (symFast54 host196 tags196_3 + 0) = 417553266435101701198237296318873600 := by
  unfold symFast54
  rw [shardsOK196_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards196_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue196_54_0, shardValue196_54_1, shardValue196_54_2, shardValue196_54_3, shardValue196_54_4]
  decide +kernel

end Erdos23Certificate90H8Core
