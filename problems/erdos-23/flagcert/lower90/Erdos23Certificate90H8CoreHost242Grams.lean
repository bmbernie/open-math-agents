import Erdos23Certificate90H8CoreHost242GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm242 : Symmetric host242 := by
  have eq : host242 = Erdos23Enumeration.matrix 8 67242099 := Erdos23Certificate90H8.padded_eq 67242099 padding242 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number242_Grams0 : (treeFast38 host242 tags242_4 + 0) = -112125519442738991938044794798361600 := by
  rw [add_zero]
  exact ((treeFastOK38 host242 tags242_4).trans (boostFastOK38 host242 tags242_4).symm).trans halfNumber242_38

theorem number242_Grams1 : (treeFast41 host242 tags242_4 + 0) = 294914975608882419098569291752099840 := by
  rw [add_zero]
  exact ((treeFastOK41 host242 tags242_4).trans (boostFastOK41 host242 tags242_4).symm).trans halfNumber242_41

theorem number242_Grams2 : (symFast44 host242 tags242_2 + 0) = 73247017986830055349787006199398400 := by
  rw [add_zero]
  exact ((symFastOK44 host242 tags242_2).trans (quadFastOK44 host242 computedSymm242 tags242_2 tagOK242_2).symm).trans halfNumber242_44

theorem number242_Grams3 : (treeFast46 host242 tags242_4 + 0) = -64218263791785620675104747334983680 := by
  rw [add_zero]
  exact ((treeFastOK46 host242 tags242_4).trans (halfFastOK46 host242 tags242_4).symm).trans halfNumber242_46

theorem number242_Grams4 : (treeFast47 host242 tags242_4 + 0) = 177036292705693535679929680916920320 := by
  rw [add_zero]
  exact ((treeFastOK47 host242 tags242_4).trans (boostFastOK47 host242 tags242_4).symm).trans halfNumber242_47

theorem number242_Grams5 : (symFast48 host242 tags242_3 + 0) = 139153375597421727838176330391603200 := by
  rw [add_zero]
  exact ((symFastOK48 host242 tags242_3).trans (quadFastOK48 host242 computedSymm242 tags242_3 tagOK242_3).symm).trans halfNumber242_48

theorem number242_Grams6 : (treeFast49 host242 tags242_4 + 0) = 128670315585343003933101374383964160 := by
  rw [add_zero]
  exact ((treeFastOK49 host242 tags242_4).trans (boostFastOK49 host242 tags242_4).symm).trans halfNumber242_49

theorem number242_Grams7 : (treeFast50 host242 tags242_4 + 0) = -459842717758711669141760175881502720 := by
  rw [add_zero]
  exact ((treeFastOK50 host242 tags242_4).trans (halfFastOK50 host242 tags242_4).symm).trans halfNumber242_50

theorem number242_Grams8 : (treeFast51 host242 tags242_4 + 0) = -47554310568385177698572810424460800 := by
  rw [add_zero]
  exact ((treeFastOK51 host242 tags242_4).trans (boostFastOK51 host242 tags242_4).symm).trans halfNumber242_51

theorem number242_Grams9 : (symFast53 host242 tags242_3 + 0) = 43764024009258042935821094670336000 := by
  rw [add_zero]
  exact ((symFastOK53 host242 tags242_3).trans (quadFastOK53 host242 computedSymm242 tags242_3 tagOK242_3).symm).trans halfNumber242_53

theorem number242_Grams10 : (symFast54 host242 tags242_3 + 0) = -46001641962000152917350595038412800 := by
  rw [add_zero]
  exact ((symFastOK54 host242 tags242_3).trans (quadFastOK54 host242 computedSymm242 tags242_3 tagOK242_3).symm).trans halfNumber242_54

end Erdos23Certificate90H8Core
