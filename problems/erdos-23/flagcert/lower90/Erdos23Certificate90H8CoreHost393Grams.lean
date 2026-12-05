import Erdos23Certificate90H8CoreHost393GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost393GramsShards44
import Erdos23Certificate90H8CoreHost393GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number393_Grams2 :
    (symFast44 host393 tags393_2 + 0) = -28490443326376677275174693122867200 := by
  unfold symFast44
  rw [shardsOK393_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards393_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue393_44_0, shardValue393_44_1, shardValue393_44_2, shardValue393_44_3]
  decide +kernel

theorem number393_Grams5 :
    (symFast48 host393 tags393_3 + 0) = 333531093374245776605098454493696000 := by
  unfold symFast48
  rw [shardsOK393_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards393_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue393_48_0, shardValue393_48_1, shardValue393_48_2, shardValue393_48_3, shardValue393_48_4, shardValue393_48_5]
  decide +kernel

end Erdos23Certificate90H8Core
