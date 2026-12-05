import Erdos23Certificate90H8CoreHost407GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost407GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number407_Grams5 :
    (symFast48 host407 tags407_3 + 0) = 0 := by
  unfold symFast48
  rw [shardsOK407_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards407_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue407_48_0, shardValue407_48_1, shardValue407_48_2, shardValue407_48_3, shardValue407_48_4, shardValue407_48_5, shardValue407_48_6, shardValue407_48_7, shardValue407_48_8]
  decide +kernel

end Erdos23Certificate90H8Core
