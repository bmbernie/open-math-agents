import Erdos23Certificate90H8CoreHost402GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost402GramsShards44
import Erdos23Certificate90H8CoreHost402GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number402_Grams2 :
    (symFast44 host402 tags402_2 + 0) = 9475276507837490254441360726425600 := by
  unfold symFast44
  rw [shardsOK402_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards402_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue402_44_0, shardValue402_44_1, shardValue402_44_2, shardValue402_44_3]
  decide +kernel

theorem number402_Grams5 :
    (symFast48 host402 tags402_3 + 0) = 0 := by
  unfold symFast48
  rw [shardsOK402_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards402_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue402_48_0, shardValue402_48_1, shardValue402_48_2, shardValue402_48_3, shardValue402_48_4, shardValue402_48_5]
  decide +kernel

end Erdos23Certificate90H8Core
