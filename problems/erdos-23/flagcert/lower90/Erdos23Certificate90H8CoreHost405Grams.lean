import Erdos23Certificate90H8CoreHost405GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost405GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number405_Grams5 :
    (symFast48 host405 tags405_3 + 0) = -246377659025817590774721487208755200 := by
  unfold symFast48
  rw [shardsOK405_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards405_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue405_48_0, shardValue405_48_1, shardValue405_48_2, shardValue405_48_3, shardValue405_48_4, shardValue405_48_5, shardValue405_48_6, shardValue405_48_7]
  decide +kernel

end Erdos23Certificate90H8Core
