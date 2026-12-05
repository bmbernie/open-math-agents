import Erdos23Certificate90H8CoreHost187GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost187GramsShards44
import Erdos23Certificate90H8CoreHost187GramsShards48
import Erdos23Certificate90H8CoreHost187GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number187_Grams2 :
    (symFast44 host187 tags187_2 + 0) = -6000606559892618006948940319948800 := by
  unfold symFast44
  rw [shardsOK187_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards187_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue187_44_0, shardValue187_44_1, shardValue187_44_2, shardValue187_44_3]
  decide +kernel

theorem number187_Grams5 :
    (symFast48 host187 tags187_3 + 0) = -116322609239384781992951366715340800 := by
  unfold symFast48
  rw [shardsOK187_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards187_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue187_48_0, shardValue187_48_1, shardValue187_48_2, shardValue187_48_3]
  decide +kernel

theorem number187_Grams10 :
    (symFast54 host187 tags187_3 + 0) = -384190394403182866644175169539276800 := by
  unfold symFast54
  rw [shardsOK187_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards187_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue187_54_0, shardValue187_54_1, shardValue187_54_2, shardValue187_54_3, shardValue187_54_4]
  decide +kernel

end Erdos23Certificate90H8Core
