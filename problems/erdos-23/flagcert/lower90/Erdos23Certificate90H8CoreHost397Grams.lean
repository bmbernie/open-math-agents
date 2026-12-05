import Erdos23Certificate90H8CoreHost397GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost397GramsShards44
import Erdos23Certificate90H8CoreHost397GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number397_Grams2 :
    (symFast44 host397 tags397_2 + 0) = -8478841987289206763599254346137600 := by
  unfold symFast44
  rw [shardsOK397_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards397_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue397_44_0, shardValue397_44_1, shardValue397_44_2, shardValue397_44_3, shardValue397_44_4]
  decide +kernel

theorem number397_Grams5 :
    (symFast48 host397 tags397_3 + 0) = -84087422632533793923125084344320000 := by
  unfold symFast48
  rw [shardsOK397_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards397_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue397_48_0, shardValue397_48_1, shardValue397_48_2, shardValue397_48_3, shardValue397_48_4, shardValue397_48_5, shardValue397_48_6]
  decide +kernel

end Erdos23Certificate90H8Core
