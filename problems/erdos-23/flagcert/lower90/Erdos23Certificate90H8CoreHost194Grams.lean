import Erdos23Certificate90H8CoreHost194GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost194GramsShards44
import Erdos23Certificate90H8CoreHost194GramsShards48
import Erdos23Certificate90H8CoreHost194GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number194_Grams2 :
    (symFast44 host194 tags194_2 + 0) = -31008363424377864200951898960691200 := by
  unfold symFast44
  rw [shardsOK194_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards194_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue194_44_0, shardValue194_44_1, shardValue194_44_2, shardValue194_44_3]
  decide +kernel

theorem number194_Grams5 :
    (symFast48 host194 tags194_3 + 0) = 57612142816161819763226144037580800 := by
  unfold symFast48
  rw [shardsOK194_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards194_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue194_48_0, shardValue194_48_1, shardValue194_48_2, shardValue194_48_3, shardValue194_48_4]
  decide +kernel

theorem number194_Grams10 :
    (symFast54 host194 tags194_3 + 0) = 610853176594891201879248946878873600 := by
  unfold symFast54
  rw [shardsOK194_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards194_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue194_54_0, shardValue194_54_1, shardValue194_54_2, shardValue194_54_3, shardValue194_54_4]
  decide +kernel

end Erdos23Certificate90H8Core
