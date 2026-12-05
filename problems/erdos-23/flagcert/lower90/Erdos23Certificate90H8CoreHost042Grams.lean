import Erdos23Certificate90H8CoreHost042GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost042GramsShards53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number42_Grams9 :
    (symFast53 host42 tags42_3 + 0) = -318083970261491637420924002632089600 := by
  unfold symFast53
  rw [shardsOK42_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards42_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue42_53_0, shardValue42_53_1, shardValue42_53_2, shardValue42_53_3, shardValue42_53_4, shardValue42_53_5]
  decide +kernel

end Erdos23Certificate90H8Core
