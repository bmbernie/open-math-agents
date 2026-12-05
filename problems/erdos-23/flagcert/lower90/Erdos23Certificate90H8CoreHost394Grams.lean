import Erdos23Certificate90H8CoreHost394GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost394GramsShards44
import Erdos23Certificate90H8CoreHost394GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number394_Grams2 :
    (symFast44 host394 tags394_2 + 0) = -16875202520927991037995696173875200 := by
  unfold symFast44
  rw [shardsOK394_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards394_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue394_44_0, shardValue394_44_1, shardValue394_44_2, shardValue394_44_3, shardValue394_44_4]
  decide +kernel

theorem number394_Grams5 :
    (symFast48 host394 tags394_3 + 0) = 348832976192709086565910985613004800 := by
  unfold symFast48
  rw [shardsOK394_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards394_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue394_48_0, shardValue394_48_1, shardValue394_48_2, shardValue394_48_3, shardValue394_48_4, shardValue394_48_5, shardValue394_48_6]
  decide +kernel

end Erdos23Certificate90H8Core
