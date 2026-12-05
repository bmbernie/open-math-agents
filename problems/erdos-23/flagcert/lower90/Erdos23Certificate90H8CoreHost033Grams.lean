import Erdos23Certificate90H8CoreHost033GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost033GramsShards51
import Erdos23Certificate90H8CoreHost033GramsShards53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number33_Grams8 :
    (treeFast51 host33 tags33_4 + 0) = -2769434467941750481279141904713420800 := by
  unfold treeFast51
  rw [shardsOK33_51, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards33_51, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue33_51_0, shardValue33_51_1, shardValue33_51_2, shardValue33_51_3]
  decide +kernel

theorem number33_Grams9 :
    (symFast53 host33 tags33_3 + 0) = 780906404136095975585576594460672000 := by
  unfold symFast53
  rw [shardsOK33_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards33_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue33_53_0, shardValue33_53_1, shardValue33_53_2, shardValue33_53_3, shardValue33_53_4, shardValue33_53_5, shardValue33_53_6, shardValue33_53_7]
  decide +kernel

end Erdos23Certificate90H8Core
