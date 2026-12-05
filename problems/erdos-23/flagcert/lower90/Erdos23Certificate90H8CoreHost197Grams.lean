import Erdos23Certificate90H8CoreHost197GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost197GramsShards44
import Erdos23Certificate90H8CoreHost197GramsShards48
import Erdos23Certificate90H8CoreHost197GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number197_Grams2 :
    (symFast44 host197 tags197_2 + 0) = 59747517012126754785735469655654400 := by
  unfold symFast44
  rw [shardsOK197_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards197_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue197_44_0, shardValue197_44_1, shardValue197_44_2, shardValue197_44_3]
  decide +kernel

theorem number197_Grams5 :
    (symFast48 host197 tags197_3 + 0) = 128035651511199227682559643486208000 := by
  unfold symFast48
  rw [shardsOK197_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards197_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue197_48_0, shardValue197_48_1, shardValue197_48_2, shardValue197_48_3]
  decide +kernel

theorem number197_Grams10 :
    (symFast54 host197 tags197_3 + 0) = 442766391956777904432369826716057600 := by
  unfold symFast54
  rw [shardsOK197_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards197_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue197_54_0, shardValue197_54_1, shardValue197_54_2, shardValue197_54_3, shardValue197_54_4, shardValue197_54_5]
  decide +kernel

end Erdos23Certificate90H8Core
