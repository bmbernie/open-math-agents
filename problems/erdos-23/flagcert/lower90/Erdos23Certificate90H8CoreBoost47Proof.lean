import Erdos23Certificate90H8CoreBoost47Window00
import Erdos23Certificate90H8CoreBoost47Window01
import Erdos23Certificate90H8CoreBoost47Window02
import Erdos23Certificate90H8CoreBoost47Window03
import Erdos23Certificate90H8CoreBoost47Window04
import Erdos23Certificate90H8CoreBoost47Window05
import Erdos23Certificate90H8CoreBoost47Window06
import Erdos23Certificate90H8CoreBoost47Window07
import Erdos23Certificate90H8CoreBoost47Window08
import Erdos23Certificate90H8CoreBoost47Window09
import Erdos23Certificate90H8CoreBoost47Window10
import Erdos23Certificate90H8CoreBoost47Window11
import Erdos23Certificate90H8CoreBoost47Window12
import Erdos23Certificate90H8CoreBoost47Window13
import Erdos23Certificate90H8CoreBoost47Window14
import Erdos23Certificate90H8CoreBoost47Window15
import Erdos23Certificate90H8CoreHalf47Proof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

private theorem boostOK47 : checkMemoTree halfCoeff47 boostTree47 = true := by
  simp only [boostTree47,checkMemoTree,boostOK47_0, boostOK47_1, boostOK47_2, boostOK47_3, boostOK47_4, boostOK47_5, boostOK47_6, boostOK47_7, boostOK47_8, boostOK47_9, boostOK47_10, boostOK47_11, boostOK47_12, boostOK47_13, boostOK47_14, boostOK47_15, Bool.and_self]

theorem boostFastOK47 (B : Matrix 8) (tags : List (RootTag 8)) :
    boostFast47 B tags = fast47 B tags := by
  unfold boostFast47
  simp only [memoTreeCoefficient_eq _ _ _ boostOK47]
  exact halfFastOK47 B tags

end Erdos23Certificate90H8Core
