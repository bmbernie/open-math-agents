import Erdos23Certificate90H8CoreHost340GramsMemoPureB38B41B47B49B51
import Erdos23Certificate90H8CoreBoost38Proof
import Erdos23Certificate90H8CoreBoost41Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreBoost47Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreBoost49Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreBoost51Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8HostPadding

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core Erdos23Enumeration

private theorem computedSymm340 : Symmetric host340 := by
  have eq : host340 = Erdos23Enumeration.matrix 8 19077555 := Erdos23Certificate90H8.padded_eq 19077555 padding340 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number340_Grams0 : (treeFast38 host340 tags340_4 + 0) = -3861954890056141453959006203627397120 := by
  rw [add_zero]
  exact ((treeFastOK38 host340 tags340_4).trans (boostFastOK38 host340 tags340_4).symm).trans halfNumber340_38

theorem number340_Grams1 : (treeFast41 host340 tags340_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host340 tags340_4).trans (boostFastOK41 host340 tags340_4).symm).trans halfNumber340_41

theorem number340_Grams2 : (symFast44 host340 tags340_2 + 0) = -31919948965948281591615327004262400 := by
  rw [add_zero]
  exact ((symFastOK44 host340 tags340_2).trans (quadFastOK44 host340 computedSymm340 tags340_2 tagOK340_2).symm).trans halfNumber340_44

theorem number340_Grams3 : (treeFast46 host340 tags340_4 + 0) = 1343782717840574047736307764570050560 := by
  rw [add_zero]
  exact ((treeFastOK46 host340 tags340_4).trans (halfFastOK46 host340 tags340_4).symm).trans halfNumber340_46

theorem number340_Grams4 : (treeFast47 host340 tags340_4 + 0) = 1644407960579336338153436983887175680 := by
  rw [add_zero]
  exact ((treeFastOK47 host340 tags340_4).trans (boostFastOK47 host340 tags340_4).symm).trans halfNumber340_47

theorem number340_Grams5 : (symFast48 host340 tags340_3 + 0) = -299649619650680843735319902626406400 := by
  rw [add_zero]
  exact ((symFastOK48 host340 tags340_3).trans (quadFastOK48 host340 computedSymm340 tags340_3 tagOK340_3).symm).trans halfNumber340_48

theorem number340_Grams6 : (treeFast49 host340 tags340_4 + 0) = 1902524316137395016274109360918609920 := by
  rw [add_zero]
  exact ((treeFastOK49 host340 tags340_4).trans (boostFastOK49 host340 tags340_4).symm).trans halfNumber340_49

theorem number340_Grams7 : (treeFast50 host340 tags340_4 + 0) = 892141314300338864538951639985766400 := by
  rw [add_zero]
  exact ((treeFastOK50 host340 tags340_4).trans (halfFastOK50 host340 tags340_4).symm).trans halfNumber340_50

theorem number340_Grams8 : (treeFast51 host340 tags340_4 + 0) = -511044393662294167142446750780584960 := by
  rw [add_zero]
  exact ((treeFastOK51 host340 tags340_4).trans (boostFastOK51 host340 tags340_4).symm).trans halfNumber340_51

theorem number340_Grams9 : (symFast53 host340 tags340_3 + 0) = 462319099627897624842389072535091200 := by
  rw [add_zero]
  exact ((symFastOK53 host340 tags340_3).trans (quadFastOK53 host340 computedSymm340 tags340_3 tagOK340_3).symm).trans halfNumber340_53

theorem number340_Grams10 : (symFast54 host340 tags340_3 + 0) = -267651964439061258099010178108620800 := by
  rw [add_zero]
  exact ((symFastOK54 host340 tags340_3).trans (quadFastOK54 host340 computedSymm340 tags340_3 tagOK340_3).symm).trans halfNumber340_54

end Erdos23Certificate90H8Core
