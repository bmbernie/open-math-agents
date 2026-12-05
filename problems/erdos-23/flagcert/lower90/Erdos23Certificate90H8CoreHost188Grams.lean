import Erdos23Certificate90H8CoreHost188GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost188GramsShards44
import Erdos23Certificate90H8CoreHost188GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number188_Grams2 :
    (symFast44 host188 tags188_2 + 0) = -35779491591048791477062371783475200 := by
  unfold symFast44
  rw [shardsOK188_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards188_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue188_44_0, shardValue188_44_1, shardValue188_44_2, shardValue188_44_3]
  decide +kernel

theorem number188_Grams5 :
    (symFast48 host188 tags188_3 + 0) = -37777785545170422042078767874048000 := by
  unfold symFast48
  rw [shardsOK188_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards188_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue188_48_0, shardValue188_48_1, shardValue188_48_2, shardValue188_48_3]
  decide +kernel

end Erdos23Certificate90H8Core
