import Erdos23Certificate90H8CoreHost195GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost195GramsShards44
import Erdos23Certificate90H8CoreHost195GramsShards48
import Erdos23Certificate90H8CoreHost195GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number195_Grams2 :
    (symFast44 host195 tags195_2 + 0) = 62326933412618711490212470328524800 := by
  unfold symFast44
  rw [shardsOK195_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards195_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue195_44_0, shardValue195_44_1, shardValue195_44_2, shardValue195_44_3]
  decide +kernel

theorem number195_Grams5 :
    (symFast48 host195 tags195_3 + 0) = 166796816139751962985421996847513600 := by
  unfold symFast48
  rw [shardsOK195_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards195_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue195_48_0, shardValue195_48_1, shardValue195_48_2, shardValue195_48_3]
  decide +kernel

theorem number195_Grams10 :
    (symFast54 host195 tags195_3 + 0) = 306211835641830383992508395536384000 := by
  unfold symFast54
  rw [shardsOK195_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards195_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue195_54_0, shardValue195_54_1, shardValue195_54_2, shardValue195_54_3, shardValue195_54_4, shardValue195_54_5]
  decide +kernel

end Erdos23Certificate90H8Core
