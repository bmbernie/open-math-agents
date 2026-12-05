import Erdos23Certificate101To102H8CoreRankSym33Auto3
import Erdos23Certificate101To102H8CoreRankSym33Rows42

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem rankedSigns33_3_42 : (symRows33_42.all fun (_, row) =>
    checkRankSign 110 row rankMap33_3 1 || checkRankSign 110 row rankMap33_3 (-1)) = true := by
  decide +kernel

end Erdos23Certificate101To102H8Core
