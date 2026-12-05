import Erdos23Certificate90H8CoreHost040GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost040GramsShards53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number40_Grams9 :
    (symFast53 host40 tags40_3 + 0) = 61302694212168060848126308484198400 := by
  unfold symFast53
  rw [shardsOK40_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards40_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue40_53_0, shardValue40_53_1, shardValue40_53_2, shardValue40_53_3, shardValue40_53_4, shardValue40_53_5]
  decide +kernel

end Erdos23Certificate90H8Core
