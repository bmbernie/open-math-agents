import Erdos23Certificate90H8CoreHost088GramsMemoPure
import Erdos23Certificate90H8CoreHalf38Proof
import Erdos23Certificate90H8CoreHalf41Proof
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

private theorem computedSymm88 : Symmetric host88 := by
  have eq : host88 = Erdos23Enumeration.matrix 8 67166483 := Erdos23Certificate90H8.padded_eq 67166483 padding88 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number88_Grams0 : (treeFast38 host88 tags88_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host88 tags88_4).trans (halfFastOK38 host88 tags88_4).symm).trans halfNumber88_38

theorem number88_Grams1 : (treeFast41 host88 tags88_4 + 0) = 755156383795961168153963229005967360 := by
  rw [add_zero]
  exact ((treeFastOK41 host88 tags88_4).trans (halfFastOK41 host88 tags88_4).symm).trans halfNumber88_41

theorem number88_Grams2 : (symFast44 host88 tags88_2 + 0) = -8837393285132155661803331243212800 := by
  rw [add_zero]
  exact ((symFastOK44 host88 tags88_2).trans (quadFastOK44 host88 computedSymm88 tags88_2 tagOK88_2).symm).trans halfNumber88_44

theorem number88_Grams3 : (treeFast46 host88 tags88_4 + 0) = 212108306288418601534247593745203200 := by
  rw [add_zero]
  exact ((treeFastOK46 host88 tags88_4).trans (halfFastOK46 host88 tags88_4).symm).trans halfNumber88_46

theorem number88_Grams4 : (treeFast47 host88 tags88_4 + 0) = 97852334840969012282109156630528000 := by
  rw [add_zero]
  exact ((treeFastOK47 host88 tags88_4).trans (halfFastOK47 host88 tags88_4).symm).trans halfNumber88_47

theorem number88_Grams5 : (symFast48 host88 tags88_3 + 0) = 69867377077832286602331327812812800 := by
  rw [add_zero]
  exact ((symFastOK48 host88 tags88_3).trans (quadFastOK48 host88 computedSymm88 tags88_3 tagOK88_3).symm).trans halfNumber88_48

theorem number88_Grams6 : (treeFast49 host88 tags88_4 + 0) = -1089204916087806811775399807785082880 := by
  rw [add_zero]
  exact ((treeFastOK49 host88 tags88_4).trans (halfFastOK49 host88 tags88_4).symm).trans halfNumber88_49

theorem number88_Grams7 : (treeFast50 host88 tags88_4 + 0) = -486426522077474143297324633971425280 := by
  rw [add_zero]
  exact ((treeFastOK50 host88 tags88_4).trans (halfFastOK50 host88 tags88_4).symm).trans halfNumber88_50

theorem number88_Grams8 : (treeFast51 host88 tags88_4 + 0) = 94001083357855813034905701405880320 := by
  rw [add_zero]
  exact ((treeFastOK51 host88 tags88_4).trans (boostFastOK51 host88 tags88_4).symm).trans halfNumber88_51

theorem number88_Grams9 : (symFast53 host88 tags88_3 + 0) = -258482222079623500726952920408780800 := by
  rw [add_zero]
  exact ((symFastOK53 host88 tags88_3).trans (quadFastOK53 host88 computedSymm88 tags88_3 tagOK88_3).symm).trans halfNumber88_53

theorem number88_Grams10 : (symFast54 host88 tags88_3 + 0) = -435191884975895404406677816482201600 := by
  rw [add_zero]
  exact ((symFastOK54 host88 tags88_3).trans (quadFastOK54 host88 computedSymm88 tags88_3 tagOK88_3).symm).trans halfNumber88_54

end Erdos23Certificate90H8Core
