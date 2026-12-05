import Erdos23Certificate90H8CoreHost043GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost043GramsShards53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number43_Grams9 :
    (symFast53 host43 tags43_3 + 0) = -418778932467991308962445611512012800 := by
  unfold symFast53
  rw [shardsOK43_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards43_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue43_53_0, shardValue43_53_1, shardValue43_53_2, shardValue43_53_3, shardValue43_53_4, shardValue43_53_5]
  decide +kernel

end Erdos23Certificate90H8Core
