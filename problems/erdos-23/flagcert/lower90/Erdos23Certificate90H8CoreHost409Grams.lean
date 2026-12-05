import Erdos23Certificate90H8CoreHost409GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost409GramsShards48
import Erdos23Certificate90H8CoreHost409GramsShards51

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number409_Grams5 :
    (fast48 host409 tags409_3 + 0) = 0 := by
  unfold fast48
  rw [shardsOK409_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards409_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue409_48_0, shardValue409_48_1, shardValue409_48_2, shardValue409_48_3, shardValue409_48_4, shardValue409_48_5, shardValue409_48_6, shardValue409_48_7, shardValue409_48_8, shardValue409_48_9]
  decide +kernel

theorem number409_Grams8 :
    (fast51 host409 tags409_4 + 0) = 172283065800035093181021912750489600 := by
  unfold fast51
  rw [shardsOK409_51, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards409_51, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue409_51_0]
  decide +kernel

end Erdos23Certificate90H8Core
