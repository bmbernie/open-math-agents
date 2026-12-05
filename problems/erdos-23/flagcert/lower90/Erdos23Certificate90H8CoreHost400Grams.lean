import Erdos23Certificate90H8CoreHost400GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost400GramsShards44
import Erdos23Certificate90H8CoreHost400GramsShards48

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number400_Grams2 :
    (symFast44 host400 tags400_2 + 0) = -176612258244627534770582029133414400 := by
  unfold symFast44
  rw [shardsOK400_44, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards400_44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue400_44_0, shardValue400_44_1, shardValue400_44_2, shardValue400_44_3, shardValue400_44_4]
  decide +kernel

theorem number400_Grams5 :
    (symFast48 host400 tags400_3 + 0) = 191641027827818737651108323962880000 := by
  unfold symFast48
  rw [shardsOK400_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards400_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue400_48_0, shardValue400_48_1, shardValue400_48_2, shardValue400_48_3, shardValue400_48_4, shardValue400_48_5, shardValue400_48_6, shardValue400_48_7]
  decide +kernel

end Erdos23Certificate90H8Core
