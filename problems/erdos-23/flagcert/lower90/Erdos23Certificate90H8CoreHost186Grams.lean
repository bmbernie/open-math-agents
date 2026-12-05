import Erdos23Certificate90H8CoreHost186GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost186GramsShards44
import Erdos23Certificate90H8CoreHost186GramsShards48
import Erdos23Certificate90H8CoreHost186GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number186_Grams2 :
    (symFast44 host186 tags186_2 + 0) = 36421308891608506649166981788467200 := by
  unfold symFast44
  rw [shardsOK186_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards186_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue186_44_0, shardValue186_44_1, shardValue186_44_2, shardValue186_44_3]
  decide +kernel

theorem number186_Grams5 :
    (symFast48 host186 tags186_3 + 0) = 22739160442600027582495379489433600 := by
  unfold symFast48
  rw [shardsOK186_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards186_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue186_48_0, shardValue186_48_1, shardValue186_48_2, shardValue186_48_3]
  decide +kernel

theorem number186_Grams10 :
    (symFast54 host186 tags186_3 + 0) = 52367883782649490084988050735104000 := by
  unfold symFast54
  rw [shardsOK186_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards186_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue186_54_0, shardValue186_54_1, shardValue186_54_2, shardValue186_54_3, shardValue186_54_4]
  decide +kernel

end Erdos23Certificate90H8Core
