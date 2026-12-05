import Erdos23Certificate90H8CoreHost009GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost009GramsShards53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number9_Grams9 :
    (tg53 host9 tags9_3 + 0) = 102494946470815229256437992487884800 := by
  unfold tg53
  rw [shardsOK9_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards9_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue9_53_0, shardValue9_53_1, shardValue9_53_2, shardValue9_53_3, shardValue9_53_4, shardValue9_53_5, shardValue9_53_6, shardValue9_53_7]
  decide +kernel

end Erdos23Certificate90H8Core
