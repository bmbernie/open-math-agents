import Erdos23Certificate90H8CoreHost001GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost001GramsShards53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number1_Grams9 :
    (tg53 host1 tags1_3 + 0) = -102035146814950975938158800859136000 := by
  unfold tg53
  rw [shardsOK1_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards1_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue1_53_0, shardValue1_53_1, shardValue1_53_2, shardValue1_53_3, shardValue1_53_4, shardValue1_53_5, shardValue1_53_6, shardValue1_53_7, shardValue1_53_8, shardValue1_53_9]
  decide +kernel

end Erdos23Certificate90H8Core
