import Erdos23Certificate90H8CoreBoost38Window00
import Erdos23Certificate90H8CoreBoost38Window01
import Erdos23Certificate90H8CoreBoost38Window02
import Erdos23Certificate90H8CoreBoost38Window03
import Erdos23Certificate90H8CoreBoost38Window04
import Erdos23Certificate90H8CoreBoost38Window05
import Erdos23Certificate90H8CoreBoost38Window06
import Erdos23Certificate90H8CoreBoost38Window07
import Erdos23Certificate90H8CoreBoost38Window08
import Erdos23Certificate90H8CoreBoost38Window09
import Erdos23Certificate90H8CoreBoost38Window10
import Erdos23Certificate90H8CoreBoost38Window11
import Erdos23Certificate90H8CoreBoost38Window12
import Erdos23Certificate90H8CoreBoost38Window13
import Erdos23Certificate90H8CoreBoost38Window14
import Erdos23Certificate90H8CoreBoost38Window15
import Erdos23Certificate90H8CoreHalf38Proof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

private theorem boostOK38 : checkMemoTree halfCoeff38 boostTree38 = true := by
  simp only [boostTree38,checkMemoTree,boostOK38_0, boostOK38_1, boostOK38_2, boostOK38_3, boostOK38_4, boostOK38_5, boostOK38_6, boostOK38_7, boostOK38_8, boostOK38_9, boostOK38_10, boostOK38_11, boostOK38_12, boostOK38_13, boostOK38_14, boostOK38_15, Bool.and_self]

theorem boostFastOK38 (B : Matrix 8) (tags : List (RootTag 8)) :
    boostFast38 B tags = fast38 B tags := by
  unfold boostFast38
  simp only [memoTreeCoefficient_eq _ _ _ boostOK38]
  exact halfFastOK38 B tags

end Erdos23Certificate90H8Core
