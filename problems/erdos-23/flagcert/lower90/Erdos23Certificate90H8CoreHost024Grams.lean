import Erdos23Certificate90H8CoreHost024GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost024GramsShards51
import Erdos23Certificate90H8CoreHost024GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number24_Grams8 :
    (fast51 host24 tags24_4 + 0) = -38901033981506619347209130225510400 := by
  unfold fast51
  rw [shardsOK24_51, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards24_51, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue24_51_0, shardValue24_51_1]
  decide +kernel

theorem number24_Grams10 :
    (symFast54 host24 tags24_3 + 0) = 54917187609117642434349998741913600 := by
  unfold symFast54
  rw [shardsOK24_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards24_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue24_54_0, shardValue24_54_1, shardValue24_54_2, shardValue24_54_3, shardValue24_54_4]
  decide +kernel

end Erdos23Certificate90H8Core
