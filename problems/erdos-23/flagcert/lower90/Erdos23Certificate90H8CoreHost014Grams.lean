import Erdos23Certificate90H8CoreHost014GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost014GramsShards51

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number14_Grams8 :
    (fast51 host14 tags14_4 + 0) = -139921885276333810204460825823805440 := by
  unfold fast51
  rw [shardsOK14_51, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards14_51, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue14_51_0, shardValue14_51_1, shardValue14_51_2]
  decide +kernel

end Erdos23Certificate90H8Core
