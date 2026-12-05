import Erdos23Certificate90H8CoreHost041GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost041GramsShards51
import Erdos23Certificate90H8CoreHost041GramsShards53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number41_Grams8 :
    (treeFast51 host41 tags41_4 + 0) = 371470032073783290404992898554214400 := by
  unfold treeFast51
  rw [shardsOK41_51, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards41_51, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue41_51_0, shardValue41_51_1, shardValue41_51_2]
  decide +kernel

theorem number41_Grams9 :
    (symFast53 host41 tags41_3 + 0) = 66235900655130233091520941680025600 := by
  unfold symFast53
  rw [shardsOK41_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards41_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue41_53_0, shardValue41_53_1, shardValue41_53_2, shardValue41_53_3, shardValue41_53_4, shardValue41_53_5, shardValue41_53_6]
  decide +kernel

end Erdos23Certificate90H8Core
