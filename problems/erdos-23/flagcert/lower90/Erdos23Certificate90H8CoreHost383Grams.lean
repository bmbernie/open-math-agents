import Erdos23Certificate90H8CoreHost383GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost383GramsShards44
import Erdos23Certificate90H8CoreHost383GramsShards48
import Erdos23Certificate90H8CoreHost383GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number383_Grams2 :
    (symFast44 host383 tags383_2 + 0) = 91029317332647519151551847622246400 := by
  unfold symFast44
  rw [shardsOK383_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards383_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue383_44_0, shardValue383_44_1, shardValue383_44_2, shardValue383_44_3]
  decide +kernel

theorem number383_Grams5 :
    (symFast48 host383 tags383_3 + 0) = 0 := by
  unfold symFast48
  rw [shardsOK383_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards383_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue383_48_0, shardValue383_48_1, shardValue383_48_2, shardValue383_48_3]
  decide +kernel

theorem number383_Grams10 :
    (symFast54 host383 tags383_3 + 0) = -1318925112339767147590944957412147200 := by
  unfold symFast54
  rw [shardsOK383_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards383_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue383_54_0, shardValue383_54_1, shardValue383_54_2, shardValue383_54_3, shardValue383_54_4]
  decide +kernel

end Erdos23Certificate90H8Core
