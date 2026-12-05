import Erdos23Certificate90H8CoreHost395GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost395GramsShards44
import Erdos23Certificate90H8CoreHost395GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number395_Grams2 :
    (symFast44 host395 tags395_2 + 0) = -200782662503500367394619296595968000 := by
  unfold symFast44
  rw [shardsOK395_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards395_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue395_44_0, shardValue395_44_1, shardValue395_44_2, shardValue395_44_3, shardValue395_44_4]
  decide +kernel

theorem number395_Grams5 :
    (symFast48 host395 tags395_3 + 0) = -331288091788450343502445472115302400 := by
  unfold symFast48
  rw [shardsOK395_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards395_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue395_48_0, shardValue395_48_1, shardValue395_48_2, shardValue395_48_3, shardValue395_48_4, shardValue395_48_5, shardValue395_48_6]
  decide +kernel

end Erdos23Certificate90H8Core
