import Erdos23Certificate101To102H8CoreRankSym33Auto1
import Erdos23Certificate101To102H8CoreRankSym33Rows21

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem rankedSigns33_1_21 : (symRows33_21.all fun (_, row) =>
    checkRankSign 110 row rankMap33_1 1 || checkRankSign 110 row rankMap33_1 (-1)) = true := by
  decide +kernel

end Erdos23Certificate101To102H8Core
