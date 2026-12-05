import Erdos23Certificate90H8CoreHost046GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost046GramsShards53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number46_Grams9 :
    (symFast53 host46 tags46_3 + 0) = -19084725606648247400675982002688000 := by
  unfold symFast53
  rw [shardsOK46_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards46_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue46_53_0, shardValue46_53_1, shardValue46_53_2, shardValue46_53_3, shardValue46_53_4, shardValue46_53_5]
  decide +kernel

end Erdos23Certificate90H8Core
