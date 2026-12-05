import Erdos23Certificate90H8CoreHost034GramsDirect
import FlagReplayGramChunks
import Erdos23Certificate90H8CoreHost034GramsShards51
import Erdos23Certificate90H8CoreHost034GramsShards53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core

theorem number34_Grams8 :
    (treeFast51 host34 tags34_4 + 0) = -6752353516222890034388006657324236800 := by
  unfold treeFast51
  rw [shardsOK34_51, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards34_51, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue34_51_0, shardValue34_51_1, shardValue34_51_2, shardValue34_51_3]
  decide +kernel

theorem number34_Grams9 :
    (symFast53 host34 tags34_3 + 0) = 445156334120231608909910322230784000 := by
  unfold symFast53
  rw [shardsOK34_53, Erdos23Enumeration.orbitGramTaggedChunks]
  simp only [shards34_53, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shardValue34_53_0, shardValue34_53_1, shardValue34_53_2, shardValue34_53_3, shardValue34_53_4, shardValue34_53_5, shardValue34_53_6]
  decide +kernel

end Erdos23Certificate90H8Core
