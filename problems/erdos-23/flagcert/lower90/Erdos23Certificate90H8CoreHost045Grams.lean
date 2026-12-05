import Erdos23Certificate90H8CoreHost045GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost045GramsShards53
import Erdos23Certificate90H8CoreHost045GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number45_Grams9 :
    (symFast53 host45 tags45_3 + 0) = -145399985363725151158305073982822400 := by
  unfold symFast53
  rw [shardsOK45_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards45_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue45_53_0, shardValue45_53_1, shardValue45_53_2, shardValue45_53_3, shardValue45_53_4]
  decide +kernel

theorem number45_Grams10 :
    (symFast54 host45 tags45_3 + 0) = -234835039442909495927579275011686400 := by
  unfold symFast54
  rw [shardsOK45_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards45_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue45_54_0, shardValue45_54_1, shardValue45_54_2, shardValue45_54_3, shardValue45_54_4]
  decide +kernel

end Erdos23Certificate90H8Core
