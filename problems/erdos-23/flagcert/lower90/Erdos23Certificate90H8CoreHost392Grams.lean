import Erdos23Certificate90H8CoreHost392GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost392GramsShards44
import Erdos23Certificate90H8CoreHost392GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number392_Grams2 :
    (symFast44 host392 tags392_2 + 0) = -71609454081386603462443340036505600 := by
  unfold symFast44
  rw [shardsOK392_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards392_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue392_44_0, shardValue392_44_1, shardValue392_44_2, shardValue392_44_3]
  decide +kernel

theorem number392_Grams5 :
    (symFast48 host392 tags392_3 + 0) = -3194202346945253425100328742656000 := by
  unfold symFast48
  rw [shardsOK392_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards392_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue392_48_0, shardValue392_48_1, shardValue392_48_2, shardValue392_48_3, shardValue392_48_4, shardValue392_48_5]
  decide +kernel

end Erdos23Certificate90H8Core
