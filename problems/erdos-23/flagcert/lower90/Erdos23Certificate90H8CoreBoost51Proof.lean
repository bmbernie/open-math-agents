import Erdos23Certificate90H8CoreBoost51Window00
import Erdos23Certificate90H8CoreBoost51Window01
import Erdos23Certificate90H8CoreBoost51Window02
import Erdos23Certificate90H8CoreBoost51Window03
import Erdos23Certificate90H8CoreBoost51Window04
import Erdos23Certificate90H8CoreBoost51Window05
import Erdos23Certificate90H8CoreBoost51Window06
import Erdos23Certificate90H8CoreBoost51Window07
import Erdos23Certificate90H8CoreBoost51Window08
import Erdos23Certificate90H8CoreBoost51Window09
import Erdos23Certificate90H8CoreBoost51Window10
import Erdos23Certificate90H8CoreBoost51Window11
import Erdos23Certificate90H8CoreBoost51Window12
import Erdos23Certificate90H8CoreBoost51Window13
import Erdos23Certificate90H8CoreBoost51Window14
import Erdos23Certificate90H8CoreBoost51Window15
import Erdos23Certificate90H8CoreBoost51Window16
import Erdos23Certificate90H8CoreBoost51Window17
import Erdos23Certificate90H8CoreBoost51Window18
import Erdos23Certificate90H8CoreBoost51Window19
import Erdos23Certificate90H8CoreBoost51Window20
import Erdos23Certificate90H8CoreBoost51Window21
import Erdos23Certificate90H8CoreBoost51Window22
import Erdos23Certificate90H8CoreBoost51Window23
import Erdos23Certificate90H8CoreBoost51Window24
import Erdos23Certificate90H8CoreBoost51Window25
import Erdos23Certificate90H8CoreBoost51Window26
import Erdos23Certificate90H8CoreBoost51Window27
import Erdos23Certificate90H8CoreBoost51Window28
import Erdos23Certificate90H8CoreBoost51Window29
import Erdos23Certificate90H8CoreBoost51Window30
import Erdos23Certificate90H8CoreBoost51Window31
import Erdos23Certificate90H8CoreHalf51Proof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

private theorem boostOK51 : checkMemoTree halfCoeff51 boostTree51 = true := by
  simp only [boostTree51,checkMemoTree,boostOK51_0, boostOK51_1, boostOK51_2, boostOK51_3, boostOK51_4, boostOK51_5, boostOK51_6, boostOK51_7, boostOK51_8, boostOK51_9, boostOK51_10, boostOK51_11, boostOK51_12, boostOK51_13, boostOK51_14, boostOK51_15, boostOK51_16, boostOK51_17, boostOK51_18, boostOK51_19, boostOK51_20, boostOK51_21, boostOK51_22, boostOK51_23, boostOK51_24, boostOK51_25, boostOK51_26, boostOK51_27, boostOK51_28, boostOK51_29, boostOK51_30, boostOK51_31, Bool.and_self]

theorem boostFastOK51 (B : Matrix 8) (tags : List (RootTag 8)) :
    boostFast51 B tags = fast51 B tags := by
  unfold boostFast51
  simp only [memoTreeCoefficient_eq _ _ _ boostOK51]
  exact halfFastOK51 B tags

end Erdos23Certificate90H8Core
