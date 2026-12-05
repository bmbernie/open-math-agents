import Erdos23Certificate90H8CoreHost039GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost039GramsShards53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number39_Grams9 :
    (symFast53 host39 tags39_3 + 0) = 14807539689474304323912107045376000 := by
  unfold symFast53
  rw [shardsOK39_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards39_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue39_53_0, shardValue39_53_1, shardValue39_53_2, shardValue39_53_3, shardValue39_53_4, shardValue39_53_5]
  decide +kernel

end Erdos23Certificate90H8Core
