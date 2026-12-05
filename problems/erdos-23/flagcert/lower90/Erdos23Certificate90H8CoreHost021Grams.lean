import Erdos23Certificate90H8CoreHost021GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost021GramsShards48
import Erdos23Certificate90H8CoreHost021GramsShards50

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number21_Grams5 :
    (symFast48 host21 tags21_3 + 0) = 0 := by
  unfold symFast48
  rw [shardsOK21_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards21_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue21_48_0, shardValue21_48_1]
  decide +kernel

theorem number21_Grams7 :
    (treeFast50 host21 tags21_4 + 0) = 0 := by
  unfold treeFast50
  rw [shardsOK21_50, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards21_50, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  decide +kernel

end Erdos23Certificate90H8Core
