import Erdos23Certificate90H8CoreHost019GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost019GramsShards48
import Erdos23Certificate90H8CoreHost019GramsShards50

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number19_Grams5 :
    (symFast48 host19 tags19_3 + 0) = -11306152127412115769680167915878400 := by
  unfold symFast48
  rw [shardsOK19_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards19_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue19_48_0]
  decide +kernel

theorem number19_Grams7 :
    (treeFast50 host19 tags19_4 + 0) = 366969832269483562681266596724940800 := by
  unfold treeFast50
  rw [shardsOK19_50, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards19_50, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue19_50_0]
  decide +kernel

end Erdos23Certificate90H8Core
