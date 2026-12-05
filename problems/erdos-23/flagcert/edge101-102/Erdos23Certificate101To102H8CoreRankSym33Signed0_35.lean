import Erdos23Certificate101To102H8CoreRankSym33Auto0
import Erdos23Certificate101To102H8CoreRankSym33Rows35

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem rankedSigns33_0_35 : (symRows33_35.all fun (_, row) =>
    checkRankSign 110 row rankMap33_0 1 || checkRankSign 110 row rankMap33_0 (-1)) = true := by
  decide +kernel

end Erdos23Certificate101To102H8Core
