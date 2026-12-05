import Erdos23Certificate90H8CoreHost347GramsMemoPureB38B41B51
import Erdos23Certificate90H8CoreBoost38Proof
import Erdos23Certificate90H8CoreBoost41Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreHalf47Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreHalf49Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreBoost51Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8HostPadding

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core Erdos23Enumeration

private theorem computedSymm347 : Symmetric host347 := by
  have eq : host347 = Erdos23Enumeration.matrix 8 100964787 := Erdos23Certificate90H8.padded_eq 100964787 padding347 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number347_Grams0 : (treeFast38 host347 tags347_4 + 0) = 111978677796549776716482422393241600 := by
  rw [add_zero]
  exact ((treeFastOK38 host347 tags347_4).trans (boostFastOK38 host347 tags347_4).symm).trans halfNumber347_38

theorem number347_Grams1 : (treeFast41 host347 tags347_4 + 0) = -1335577275879948318091696576947118080 := by
  rw [add_zero]
  exact ((treeFastOK41 host347 tags347_4).trans (boostFastOK41 host347 tags347_4).symm).trans halfNumber347_41

theorem number347_Grams2 : (symFast44 host347 tags347_2 + 0) = -4701463026765503812612930614067200 := by
  rw [add_zero]
  exact ((symFastOK44 host347 tags347_2).trans (quadFastOK44 host347 computedSymm347 tags347_2 tagOK347_2).symm).trans halfNumber347_44

theorem number347_Grams3 : (treeFast46 host347 tags347_4 + 0) = 1375639229219100827074353694052720640 := by
  rw [add_zero]
  exact ((treeFastOK46 host347 tags347_4).trans (halfFastOK46 host347 tags347_4).symm).trans halfNumber347_46

theorem number347_Grams4 : (treeFast47 host347 tags347_4 + 0) = -611330360265853759131303623353466880 := by
  rw [add_zero]
  exact ((treeFastOK47 host347 tags347_4).trans (halfFastOK47 host347 tags347_4).symm).trans halfNumber347_47

theorem number347_Grams5 : (symFast48 host347 tags347_3 + 0) = 142355647723134795591927015792230400 := by
  rw [add_zero]
  exact ((symFastOK48 host347 tags347_3).trans (quadFastOK48 host347 computedSymm347 tags347_3 tagOK347_3).symm).trans halfNumber347_48

theorem number347_Grams6 : (treeFast49 host347 tags347_4 + 0) = 1272932853097206141171125422474936320 := by
  rw [add_zero]
  exact ((treeFastOK49 host347 tags347_4).trans (halfFastOK49 host347 tags347_4).symm).trans halfNumber347_49

theorem number347_Grams7 : (treeFast50 host347 tags347_4 + 0) = 3689865134021202000521479667629424640 := by
  rw [add_zero]
  exact ((treeFastOK50 host347 tags347_4).trans (halfFastOK50 host347 tags347_4).symm).trans halfNumber347_50

theorem number347_Grams8 : (treeFast51 host347 tags347_4 + 0) = 101594281551593778107722292250347520 := by
  rw [add_zero]
  exact ((treeFastOK51 host347 tags347_4).trans (boostFastOK51 host347 tags347_4).symm).trans halfNumber347_51

theorem number347_Grams9 : (symFast53 host347 tags347_3 + 0) = -53936035249750402499629441126502400 := by
  rw [add_zero]
  exact ((symFastOK53 host347 tags347_3).trans (quadFastOK53 host347 computedSymm347 tags347_3 tagOK347_3).symm).trans halfNumber347_53

theorem number347_Grams10 : (symFast54 host347 tags347_3 + 0) = 27577721230799900803329596365209600 := by
  rw [add_zero]
  exact ((symFastOK54 host347 tags347_3).trans (quadFastOK54 host347 computedSymm347 tags347_3 tagOK347_3).symm).trans halfNumber347_54

end Erdos23Certificate90H8Core
