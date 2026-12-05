import Erdos23Certificate90H8CoreHost038GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost038GramsShards53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number38_Grams9 :
    (symFast53 host38 tags38_3 + 0) = -184214602283353303632972230612275200 := by
  unfold symFast53
  rw [shardsOK38_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards38_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue38_53_0, shardValue38_53_1, shardValue38_53_2, shardValue38_53_3, shardValue38_53_4, shardValue38_53_5]
  decide +kernel

end Erdos23Certificate90H8Core
