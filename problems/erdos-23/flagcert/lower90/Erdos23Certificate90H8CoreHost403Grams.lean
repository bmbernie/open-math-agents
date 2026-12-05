import Erdos23Certificate90H8CoreHost403GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost403GramsShards44
import Erdos23Certificate90H8CoreHost403GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number403_Grams2 :
    (symFast44 host403 tags403_2 + 0) = -51411155285178050540166561536409600 := by
  unfold symFast44
  rw [shardsOK403_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards403_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue403_44_0, shardValue403_44_1, shardValue403_44_2, shardValue403_44_3, shardValue403_44_4]
  decide +kernel

theorem number403_Grams5 :
    (symFast48 host403 tags403_3 + 0) = 230542074854301033551658881638195200 := by
  unfold symFast48
  rw [shardsOK403_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards403_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue403_48_0, shardValue403_48_1, shardValue403_48_2, shardValue403_48_3, shardValue403_48_4, shardValue403_48_5, shardValue403_48_6]
  decide +kernel

end Erdos23Certificate90H8Core
