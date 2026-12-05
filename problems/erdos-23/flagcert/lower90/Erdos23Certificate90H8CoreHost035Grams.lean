import Erdos23Certificate90H8CoreHost035GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost035GramsShards48
import Erdos23Certificate90H8CoreHost035GramsShards51
import Erdos23Certificate90H8CoreHost035GramsShards53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number35_Grams5 :
    (symFast48 host35 tags35_3 + 0) = 0 := by
  unfold symFast48
  rw [shardsOK35_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards35_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue35_48_0, shardValue35_48_1, shardValue35_48_2, shardValue35_48_3, shardValue35_48_4]
  decide +kernel

theorem number35_Grams8 :
    (treeFast51 host35 tags35_4 + 0) = -24578981577487042850916377753849856000 := by
  unfold treeFast51
  rw [shardsOK35_51, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards35_51, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue35_51_0, shardValue35_51_1, shardValue35_51_2, shardValue35_51_3]
  decide +kernel

theorem number35_Grams9 :
    (symFast53 host35 tags35_3 + 0) = -562016253830132324005883783907840000 := by
  unfold symFast53
  rw [shardsOK35_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards35_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue35_53_0, shardValue35_53_1, shardValue35_53_2, shardValue35_53_3, shardValue35_53_4, shardValue35_53_5, shardValue35_53_6]
  decide +kernel

end Erdos23Certificate90H8Core
