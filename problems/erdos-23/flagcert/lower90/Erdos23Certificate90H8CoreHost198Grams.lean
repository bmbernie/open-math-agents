import Erdos23Certificate90H8CoreHost198GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost198GramsShards51
import Erdos23Certificate90H8CoreHost198GramsShards53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number198_Grams8 :
    (treeFast51 host198 tags198_4 + 0) = -1588172464055000558837862070595665920 := by
  unfold treeFast51
  rw [shardsOK198_51, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards198_51, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue198_51_0, shardValue198_51_1, shardValue198_51_2, shardValue198_51_3]
  decide +kernel

theorem number198_Grams9 :
    (symFast53 host198 tags198_3 + 0) = 378370944867273563816683634154700800 := by
  unfold symFast53
  rw [shardsOK198_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards198_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue198_53_0, shardValue198_53_1, shardValue198_53_2, shardValue198_53_3, shardValue198_53_4, shardValue198_53_5, shardValue198_53_6, shardValue198_53_7]
  decide +kernel

end Erdos23Certificate90H8Core
