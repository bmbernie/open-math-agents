import Erdos23Certificate90H8CoreHost189GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost189GramsShards44
import Erdos23Certificate90H8CoreHost189GramsShards48
import Erdos23Certificate90H8CoreHost189GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number189_Grams2 :
    (symFast44 host189 tags189_2 + 0) = 19887766507841577114970878006067200 := by
  unfold symFast44
  rw [shardsOK189_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards189_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue189_44_0, shardValue189_44_1, shardValue189_44_2, shardValue189_44_3]
  decide +kernel

theorem number189_Grams5 :
    (symFast48 host189 tags189_3 + 0) = 65128680886840047739677486642278400 := by
  unfold symFast48
  rw [shardsOK189_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards189_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue189_48_0, shardValue189_48_1, shardValue189_48_2, shardValue189_48_3, shardValue189_48_4]
  decide +kernel

theorem number189_Grams10 :
    (symFast54 host189 tags189_3 + 0) = 366295698458928946311382802438553600 := by
  unfold symFast54
  rw [shardsOK189_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards189_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue189_54_0, shardValue189_54_1, shardValue189_54_2, shardValue189_54_3, shardValue189_54_4]
  decide +kernel

end Erdos23Certificate90H8Core
