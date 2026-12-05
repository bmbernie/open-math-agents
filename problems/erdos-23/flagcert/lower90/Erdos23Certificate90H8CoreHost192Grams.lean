import Erdos23Certificate90H8CoreHost192GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost192GramsShards44
import Erdos23Certificate90H8CoreHost192GramsShards48
import Erdos23Certificate90H8CoreHost192GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number192_Grams2 :
    (symFast44 host192 tags192_2 + 0) = -2227896556413344563714842702643200 := by
  unfold symFast44
  rw [shardsOK192_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards192_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue192_44_0, shardValue192_44_1, shardValue192_44_2, shardValue192_44_3]
  decide +kernel

theorem number192_Grams5 :
    (symFast48 host192 tags192_3 + 0) = -54960524182246015401098794070630400 := by
  unfold symFast48
  rw [shardsOK192_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards192_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue192_48_0, shardValue192_48_1, shardValue192_48_2, shardValue192_48_3]
  decide +kernel

theorem number192_Grams10 :
    (symFast54 host192 tags192_3 + 0) = 168832480583097683318559837546086400 := by
  unfold symFast54
  rw [shardsOK192_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards192_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue192_54_0, shardValue192_54_1, shardValue192_54_2, shardValue192_54_3, shardValue192_54_4]
  decide +kernel

end Erdos23Certificate90H8Core
