import Erdos23Certificate90H8CoreHost002GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost002GramsShards53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number2_Grams9 :
    (tg53 host2 tags2_3 + 0) = -29762507959859589754889016111513600 := by
  unfold tg53
  rw [shardsOK2_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards2_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue2_53_0, shardValue2_53_1, shardValue2_53_2, shardValue2_53_3, shardValue2_53_4, shardValue2_53_5, shardValue2_53_6, shardValue2_53_7, shardValue2_53_8]
  decide +kernel

end Erdos23Certificate90H8Core
