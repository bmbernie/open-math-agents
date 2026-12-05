import Erdos23Certificate90H8CoreHost386GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost386GramsShards44
import Erdos23Certificate90H8CoreHost386GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number386_Grams2 :
    (symFast44 host386 tags386_2 + 0) = 13044161889092770791730125108019200 := by
  unfold symFast44
  rw [shardsOK386_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards386_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue386_44_0, shardValue386_44_1, shardValue386_44_2, shardValue386_44_3]
  decide +kernel

theorem number386_Grams5 :
    (symFast48 host386 tags386_3 + 0) = 200200305194385283122497830092902400 := by
  unfold symFast48
  rw [shardsOK386_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards386_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue386_48_0, shardValue386_48_1, shardValue386_48_2, shardValue386_48_3, shardValue386_48_4]
  decide +kernel

end Erdos23Certificate90H8Core
