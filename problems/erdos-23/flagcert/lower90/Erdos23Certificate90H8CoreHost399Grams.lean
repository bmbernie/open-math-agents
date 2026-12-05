import Erdos23Certificate90H8CoreHost399GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost399GramsShards44
import Erdos23Certificate90H8CoreHost399GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number399_Grams2 :
    (symFast44 host399 tags399_2 + 0) = -82849867282775925474094467602841600 := by
  unfold symFast44
  rw [shardsOK399_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards399_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue399_44_0, shardValue399_44_1, shardValue399_44_2, shardValue399_44_3, shardValue399_44_4]
  decide +kernel

theorem number399_Grams5 :
    (symFast48 host399 tags399_3 + 0) = 62603376983398576566746701523712000 := by
  unfold symFast48
  rw [shardsOK399_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards399_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue399_48_0, shardValue399_48_1, shardValue399_48_2, shardValue399_48_3, shardValue399_48_4, shardValue399_48_5, shardValue399_48_6]
  decide +kernel

end Erdos23Certificate90H8Core
