import Erdos23Certificate90H8CoreHost184GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost184GramsShards44
import Erdos23Certificate90H8CoreHost184GramsShards48
import Erdos23Certificate90H8CoreHost184GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number184_Grams2 :
    (symFast44 host184 tags184_2 + 0) = 127823813711953671481928129013350400 := by
  unfold symFast44
  rw [shardsOK184_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards184_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue184_44_0, shardValue184_44_1, shardValue184_44_2, shardValue184_44_3]
  decide +kernel

theorem number184_Grams5 :
    (symFast48 host184 tags184_3 + 0) = 250413918765446378649825783447552000 := by
  unfold symFast48
  rw [shardsOK184_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards184_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue184_48_0, shardValue184_48_1, shardValue184_48_2, shardValue184_48_3, shardValue184_48_4]
  decide +kernel

theorem number184_Grams10 :
    (symFast54 host184 tags184_3 + 0) = 177493552412278848114047758132838400 := by
  unfold symFast54
  rw [shardsOK184_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards184_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue184_54_0, shardValue184_54_1, shardValue184_54_2, shardValue184_54_3, shardValue184_54_4]
  decide +kernel

end Erdos23Certificate90H8Core
