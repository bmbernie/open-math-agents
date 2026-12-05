import Erdos23SingleEdgeRankData
import Erdos23Certificate89H8CoreFusedGram30VectorRows30

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23SingleEdgeRank

theorem signRows30_0_30 : (sliceRows30_30.all fun (_, row) =>
    checkRankSign 110 row transformedRank0 1 || checkRankSign 110 row transformedRank0 (-1)) = true := by
  decide +kernel

end Erdos23Certificate89H8Core
