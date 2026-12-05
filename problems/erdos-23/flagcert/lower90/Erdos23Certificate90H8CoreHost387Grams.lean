import Erdos23Certificate90H8CoreHost387GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost387GramsShards44
import Erdos23Certificate90H8CoreHost387GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number387_Grams2 :
    (symFast44 host387 tags387_2 + 0) = 63340369975595256610183462246809600 := by
  unfold symFast44
  rw [shardsOK387_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards387_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue387_44_0, shardValue387_44_1, shardValue387_44_2, shardValue387_44_3]
  decide +kernel

theorem number387_Grams5 :
    (symFast48 host387 tags387_3 + 0) = -62572893967119669116661396388454400 := by
  unfold symFast48
  rw [shardsOK387_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards387_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue387_48_0, shardValue387_48_1, shardValue387_48_2, shardValue387_48_3, shardValue387_48_4]
  decide +kernel

end Erdos23Certificate90H8Core
