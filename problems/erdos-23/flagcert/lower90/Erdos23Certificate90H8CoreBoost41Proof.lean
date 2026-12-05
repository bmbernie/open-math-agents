import Erdos23Certificate90H8CoreBoost41Window00
import Erdos23Certificate90H8CoreBoost41Window01
import Erdos23Certificate90H8CoreBoost41Window02
import Erdos23Certificate90H8CoreBoost41Window03
import Erdos23Certificate90H8CoreBoost41Window04
import Erdos23Certificate90H8CoreBoost41Window05
import Erdos23Certificate90H8CoreBoost41Window06
import Erdos23Certificate90H8CoreBoost41Window07
import Erdos23Certificate90H8CoreBoost41Window08
import Erdos23Certificate90H8CoreBoost41Window09
import Erdos23Certificate90H8CoreBoost41Window10
import Erdos23Certificate90H8CoreBoost41Window11
import Erdos23Certificate90H8CoreBoost41Window12
import Erdos23Certificate90H8CoreBoost41Window13
import Erdos23Certificate90H8CoreBoost41Window14
import Erdos23Certificate90H8CoreBoost41Window15
import Erdos23Certificate90H8CoreHalf41Proof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

private theorem boostOK41 : checkMemoTree halfCoeff41 boostTree41 = true := by
  simp only [boostTree41,checkMemoTree,boostOK41_0, boostOK41_1, boostOK41_2, boostOK41_3, boostOK41_4, boostOK41_5, boostOK41_6, boostOK41_7, boostOK41_8, boostOK41_9, boostOK41_10, boostOK41_11, boostOK41_12, boostOK41_13, boostOK41_14, boostOK41_15, Bool.and_self]

theorem boostFastOK41 (B : Matrix 8) (tags : List (RootTag 8)) :
    boostFast41 B tags = fast41 B tags := by
  unfold boostFast41
  simp only [memoTreeCoefficient_eq _ _ _ boostOK41]
  exact halfFastOK41 B tags

end Erdos23Certificate90H8Core
