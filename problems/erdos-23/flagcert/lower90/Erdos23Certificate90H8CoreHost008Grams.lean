import Erdos23Certificate90H8CoreHost008GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost008GramsShards51
import Erdos23Certificate90H8CoreHost008GramsShards53
import Erdos23Certificate90H8CoreHost008GramsShards54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number8_Grams8 :
    (fast51 host8 tags8_4 + 0) = -58071957820739741791851145354076160 := by
  unfold fast51
  rw [shardsOK8_51, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards8_51, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue8_51_0, shardValue8_51_1]
  decide +kernel

theorem number8_Grams9 :
    (tg53 host8 tags8_3 + 0) = -231580149757169485977318739307212800 := by
  unfold tg53
  rw [shardsOK8_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards8_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue8_53_0, shardValue8_53_1, shardValue8_53_2, shardValue8_53_3, shardValue8_53_4, shardValue8_53_5]
  decide +kernel

theorem number8_Grams10 :
    (tg54 host8 tags8_3 + 0) = -80860611486595812337457370228326400 := by
  unfold tg54
  rw [shardsOK8_54, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards8_54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue8_54_0, shardValue8_54_1, shardValue8_54_2, shardValue8_54_3, shardValue8_54_4, shardValue8_54_5]
  decide +kernel

end Erdos23Certificate90H8Core
