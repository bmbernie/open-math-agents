import Erdos23Certificate90H8CoreHost390GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost390GramsShards44
import Erdos23Certificate90H8CoreHost390GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number390_Grams2 :
    (symFast44 host390 tags390_2 + 0) = 12657424314455548187322233099059200 := by
  unfold symFast44
  rw [shardsOK390_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards390_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue390_44_0, shardValue390_44_1, shardValue390_44_2, shardValue390_44_3]
  decide +kernel

theorem number390_Grams5 :
    (symFast48 host390 tags390_3 + 0) = -157435247073592971144099569701785600 := by
  unfold symFast48
  rw [shardsOK390_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards390_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue390_48_0, shardValue390_48_1, shardValue390_48_2, shardValue390_48_3, shardValue390_48_4, shardValue390_48_5]
  decide +kernel

end Erdos23Certificate90H8Core
