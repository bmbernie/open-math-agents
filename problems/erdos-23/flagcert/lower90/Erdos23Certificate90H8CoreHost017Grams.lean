import Erdos23Certificate90H8CoreHost017GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost017GramsShards48
import Erdos23Certificate90H8CoreHost017GramsShards49
import Erdos23Certificate90H8CoreHost017GramsShards50

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number17_Grams5 :
    (symFast48 host17 tags17_3 + 0) = 87239404745409589370427050789529600 := by
  unfold symFast48
  rw [shardsOK17_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards17_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue17_48_0]
  decide +kernel

theorem number17_Grams6 :
    (treeFast49 host17 tags17_4 + 0) = 1406583543365492364565199539234836480 := by
  unfold treeFast49
  rw [shardsOK17_49, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards17_49, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue17_49_0, shardValue17_49_1, shardValue17_49_2, shardValue17_49_3]
  decide +kernel

theorem number17_Grams7 :
    (treeFast50 host17 tags17_4 + 0) = 211079750052440154288102028584837120 := by
  unfold treeFast50
  rw [shardsOK17_50, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards17_50, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue17_50_0]
  decide +kernel

end Erdos23Certificate90H8Core
