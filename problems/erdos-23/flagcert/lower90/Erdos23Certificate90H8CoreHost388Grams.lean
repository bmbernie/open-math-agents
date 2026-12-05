import Erdos23Certificate90H8CoreHost388GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost388GramsShards44
import Erdos23Certificate90H8CoreHost388GramsShards48
import Erdos23Certificate90H8CoreHost388GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number388_Grams2 :
    (symFast44 host388 tags388_2 + 0) = 64014518639295664232647151724134400 := by
  unfold symFast44
  rw [shardsOK388_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards388_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue388_44_0, shardValue388_44_1, shardValue388_44_2, shardValue388_44_3]
  decide +kernel

theorem number388_Grams5 :
    (symFast48 host388 tags388_3 + 0) = 29879945952039925378660583168716800 := by
  unfold symFast48
  rw [shardsOK388_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards388_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue388_48_0, shardValue388_48_1, shardValue388_48_2, shardValue388_48_3, shardValue388_48_4]
  decide +kernel

theorem number388_Grams10 :
    (symFast54 host388 tags388_3 + 0) = -176171824726611225049088628011827200 := by
  unfold symFast54
  rw [shardsOK388_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards388_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue388_54_0, shardValue388_54_1, shardValue388_54_2, shardValue388_54_3, shardValue388_54_4]
  decide +kernel

end Erdos23Certificate90H8Core
