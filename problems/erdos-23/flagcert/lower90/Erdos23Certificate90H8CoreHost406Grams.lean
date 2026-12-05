import Erdos23Certificate90H8CoreHost406GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost406GramsShards48
import Erdos23Certificate90H8CoreHost406GramsShards51
import Erdos23Certificate90H8CoreHost406GramsShards53
import Erdos23Certificate90H8CoreHost406GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number406_Grams5 :
    (symFast48 host406 tags406_3 + 0) = 82028305143708121792804237074432000 := by
  unfold symFast48
  rw [shardsOK406_48, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards406_48, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue406_48_0, shardValue406_48_1, shardValue406_48_2, shardValue406_48_3, shardValue406_48_4, shardValue406_48_5, shardValue406_48_6, shardValue406_48_7]
  decide +kernel

theorem number406_Grams8 :
    (treeFast51 host406 tags406_4 + 0) = 390788588539715733944821655694581760 := by
  unfold treeFast51
  rw [shardsOK406_51, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards406_51, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue406_51_0]
  decide +kernel

theorem number406_Grams9 :
    (symFast53 host406 tags406_3 + 0) = 42829065810075092672823354328780800 := by
  unfold symFast53
  rw [shardsOK406_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards406_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue406_53_0, shardValue406_53_1, shardValue406_53_2]
  decide +kernel

theorem number406_Grams10 :
    (symFast54 host406 tags406_3 + 0) = 113978100612822730108468856664883200 := by
  unfold symFast54
  rw [shardsOK406_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards406_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue406_54_0, shardValue406_54_1]
  decide +kernel

end Erdos23Certificate90H8Core
