import Erdos23Certificate90H8CoreHost396GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost396GramsShards44
import Erdos23Certificate90H8CoreHost396GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number396_Grams2 :
    (symFast44 host396 tags396_2 + 0) = 30198753770225509212509284201267200 := by
  unfold symFast44
  rw [shardsOK396_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards396_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue396_44_0, shardValue396_44_1, shardValue396_44_2, shardValue396_44_3]
  decide +kernel

theorem number396_Grams5 :
    (symFast48 host396 tags396_3 + 0) = -336593751992791039269640970047641600 := by
  unfold symFast48
  rw [shardsOK396_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards396_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue396_48_0, shardValue396_48_1, shardValue396_48_2, shardValue396_48_3, shardValue396_48_4, shardValue396_48_5]
  decide +kernel

end Erdos23Certificate90H8Core
