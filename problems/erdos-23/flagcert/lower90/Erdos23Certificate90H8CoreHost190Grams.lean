import Erdos23Certificate90H8CoreHost190GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost190GramsShards44
import Erdos23Certificate90H8CoreHost190GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number190_Grams2 :
    (symFast44 host190 tags190_2 + 0) = 6719022066081514098323167720243200 := by
  unfold symFast44
  rw [shardsOK190_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards190_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue190_44_0, shardValue190_44_1, shardValue190_44_2]
  decide +kernel

theorem number190_Grams10 :
    (symFast54 host190 tags190_3 + 0) = 448560254280640484915426938326220800 := by
  unfold symFast54
  rw [shardsOK190_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards190_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue190_54_0, shardValue190_54_1, shardValue190_54_2, shardValue190_54_3, shardValue190_54_4]
  decide +kernel

end Erdos23Certificate90H8Core
