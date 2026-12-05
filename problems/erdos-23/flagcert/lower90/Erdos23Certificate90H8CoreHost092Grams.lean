import Erdos23Certificate90H8CoreHost092GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost092GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number92_Grams10 :
    (symFast54 host92 tags92_3 + 0) = 329842247461470057547009147650048000 := by
  unfold symFast54
  rw [shardsOK92_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards92_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue92_54_0, shardValue92_54_1, shardValue92_54_2, shardValue92_54_3, shardValue92_54_4, shardValue92_54_5]
  decide +kernel

end Erdos23Certificate90H8Core
