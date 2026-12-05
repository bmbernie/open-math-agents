import Erdos23Certificate90H8CoreHost037GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost037GramsShards51
import Erdos23Certificate90H8CoreHost037GramsShards53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number37_Grams8 :
    (treeFast51 host37 tags37_4 + 0) = 643399688736311389204467200686202880 := by
  unfold treeFast51
  rw [shardsOK37_51, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards37_51, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue37_51_0, shardValue37_51_1, shardValue37_51_2]
  decide +kernel

theorem number37_Grams9 :
    (symFast53 host37 tags37_3 + 0) = 91079657439044688723490893347328000 := by
  unfold symFast53
  rw [shardsOK37_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards37_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue37_53_0, shardValue37_53_1, shardValue37_53_2, shardValue37_53_3, shardValue37_53_4, shardValue37_53_5, shardValue37_53_6]
  decide +kernel

end Erdos23Certificate90H8Core
