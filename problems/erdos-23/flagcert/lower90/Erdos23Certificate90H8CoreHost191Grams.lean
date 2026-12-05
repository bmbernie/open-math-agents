import Erdos23Certificate90H8CoreHost191GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost191GramsShards44
import Erdos23Certificate90H8CoreHost191GramsShards48
import Erdos23Certificate90H8CoreHost191GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number191_Grams2 :
    (symFast44 host191 tags191_2 + 0) = -2767128937471397412186730065100800 := by
  unfold symFast44
  rw [shardsOK191_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards191_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue191_44_0, shardValue191_44_1, shardValue191_44_2, shardValue191_44_3]
  decide +kernel

theorem number191_Grams5 :
    (symFast48 host191 tags191_3 + 0) = 74058064954993144844191376259379200 := by
  unfold symFast48
  rw [shardsOK191_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards191_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue191_48_0, shardValue191_48_1, shardValue191_48_2, shardValue191_48_3]
  decide +kernel

theorem number191_Grams10 :
    (symFast54 host191 tags191_3 + 0) = 345325454373228403427467766946201600 := by
  unfold symFast54
  rw [shardsOK191_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards191_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue191_54_0, shardValue191_54_1, shardValue191_54_2, shardValue191_54_3, shardValue191_54_4]
  decide +kernel

end Erdos23Certificate90H8Core
