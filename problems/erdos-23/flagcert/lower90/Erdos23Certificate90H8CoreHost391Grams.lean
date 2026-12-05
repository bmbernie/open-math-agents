import Erdos23Certificate90H8CoreHost391GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost391GramsShards44
import Erdos23Certificate90H8CoreHost391GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number391_Grams2 :
    (symFast44 host391 tags391_2 + 0) = 30589734670265643252269574227558400 := by
  unfold symFast44
  rw [shardsOK391_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards391_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue391_44_0, shardValue391_44_1, shardValue391_44_2, shardValue391_44_3]
  decide +kernel

theorem number391_Grams5 :
    (symFast48 host391 tags391_3 + 0) = -18595098174069040439416614135091200 := by
  unfold symFast48
  rw [shardsOK391_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards391_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue391_48_0, shardValue391_48_1, shardValue391_48_2, shardValue391_48_3, shardValue391_48_4]
  decide +kernel

end Erdos23Certificate90H8Core
