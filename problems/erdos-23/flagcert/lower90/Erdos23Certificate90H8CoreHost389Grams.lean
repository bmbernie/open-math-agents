import Erdos23Certificate90H8CoreHost389GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost389GramsShards44
import Erdos23Certificate90H8CoreHost389GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number389_Grams2 :
    (symFast44 host389 tags389_2 + 0) = -38396108470822581076548175901491200 := by
  unfold symFast44
  rw [shardsOK389_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards389_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue389_44_0, shardValue389_44_1, shardValue389_44_2, shardValue389_44_3]
  decide +kernel

theorem number389_Grams5 :
    (symFast48 host389 tags389_3 + 0) = 19480925536353306055289094196838400 := by
  unfold symFast48
  rw [shardsOK389_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards389_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue389_48_0, shardValue389_48_1, shardValue389_48_2, shardValue389_48_3, shardValue389_48_4, shardValue389_48_5]
  decide +kernel

end Erdos23Certificate90H8Core
