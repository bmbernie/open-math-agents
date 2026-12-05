import Erdos23Certificate90H8CoreHost183GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost183GramsShards44
import Erdos23Certificate90H8CoreHost183GramsShards48
import Erdos23Certificate90H8CoreHost183GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number183_Grams2 :
    (symFast44 host183 tags183_2 + 0) = 132129866461001698842310720998604800 := by
  unfold symFast44
  rw [shardsOK183_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards183_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue183_44_0, shardValue183_44_1, shardValue183_44_2, shardValue183_44_3]
  decide +kernel

theorem number183_Grams5 :
    (symFast48 host183 tags183_3 + 0) = 433703073686962116683396055262003200 := by
  unfold symFast48
  rw [shardsOK183_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards183_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue183_48_0, shardValue183_48_1, shardValue183_48_2, shardValue183_48_3, shardValue183_48_4]
  decide +kernel

theorem number183_Grams10 :
    (symFast54 host183 tags183_3 + 0) = 434832960264828340494896030298931200 := by
  unfold symFast54
  rw [shardsOK183_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards183_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue183_54_0, shardValue183_54_1, shardValue183_54_2, shardValue183_54_3, shardValue183_54_4]
  decide +kernel

end Erdos23Certificate90H8Core
