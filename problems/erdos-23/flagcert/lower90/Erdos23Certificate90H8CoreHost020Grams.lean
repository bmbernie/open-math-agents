import Erdos23Certificate90H8CoreHost020GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost020GramsShards48
import Erdos23Certificate90H8CoreHost020GramsShards49
import Erdos23Certificate90H8CoreHost020GramsShards50

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number20_Grams5 :
    (symFast48 host20 tags20_3 + 0) = 0 := by
  unfold symFast48
  rw [shardsOK20_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards20_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue20_48_0]
  decide +kernel

theorem number20_Grams6 :
    (treeFast49 host20 tags20_4 + 0) = 4730936119651562929660121841096376320 := by
  unfold treeFast49
  rw [shardsOK20_49, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards20_49, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue20_49_0, shardValue20_49_1, shardValue20_49_2]
  decide +kernel

theorem number20_Grams7 :
    (treeFast50 host20 tags20_4 + 0) = 0 := by
  unfold treeFast50
  rw [shardsOK20_50, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards20_50, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  decide +kernel

end Erdos23Certificate90H8Core
