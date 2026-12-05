import Erdos23Certificate90H8CoreBoost49Window00
import Erdos23Certificate90H8CoreBoost49Window01
import Erdos23Certificate90H8CoreBoost49Window02
import Erdos23Certificate90H8CoreBoost49Window03
import Erdos23Certificate90H8CoreBoost49Window04
import Erdos23Certificate90H8CoreBoost49Window05
import Erdos23Certificate90H8CoreBoost49Window06
import Erdos23Certificate90H8CoreBoost49Window07
import Erdos23Certificate90H8CoreBoost49Window08
import Erdos23Certificate90H8CoreBoost49Window09
import Erdos23Certificate90H8CoreBoost49Window10
import Erdos23Certificate90H8CoreBoost49Window11
import Erdos23Certificate90H8CoreBoost49Window12
import Erdos23Certificate90H8CoreBoost49Window13
import Erdos23Certificate90H8CoreBoost49Window14
import Erdos23Certificate90H8CoreBoost49Window15
import Erdos23Certificate90H8CoreHalf49Proof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

private theorem boostOK49 : checkMemoTree halfCoeff49 boostTree49 = true := by
  simp only [boostTree49,checkMemoTree,boostOK49_0, boostOK49_1, boostOK49_2, boostOK49_3, boostOK49_4, boostOK49_5, boostOK49_6, boostOK49_7, boostOK49_8, boostOK49_9, boostOK49_10, boostOK49_11, boostOK49_12, boostOK49_13, boostOK49_14, boostOK49_15, Bool.and_self]

theorem boostFastOK49 (B : Matrix 8) (tags : List (RootTag 8)) :
    boostFast49 B tags = fast49 B tags := by
  unfold boostFast49
  simp only [memoTreeCoefficient_eq _ _ _ boostOK49]
  exact halfFastOK49 B tags

end Erdos23Certificate90H8Core
