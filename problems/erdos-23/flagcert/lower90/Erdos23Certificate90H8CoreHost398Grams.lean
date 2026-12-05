import Erdos23Certificate90H8CoreHost398GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost398GramsShards44
import Erdos23Certificate90H8CoreHost398GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number398_Grams2 :
    (symFast44 host398 tags398_2 + 0) = 67735238055995264495969469136896000 := by
  unfold symFast44
  rw [shardsOK398_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards398_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue398_44_0, shardValue398_44_1, shardValue398_44_2, shardValue398_44_3]
  decide +kernel

theorem number398_Grams5 :
    (symFast48 host398 tags398_3 + 0) = 188071945877939011707640687029964800 := by
  unfold symFast48
  rw [shardsOK398_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards398_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue398_48_0, shardValue398_48_1, shardValue398_48_2, shardValue398_48_3, shardValue398_48_4, shardValue398_48_5]
  decide +kernel

end Erdos23Certificate90H8Core
