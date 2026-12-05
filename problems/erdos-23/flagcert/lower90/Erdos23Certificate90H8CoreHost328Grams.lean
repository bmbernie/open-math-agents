import Erdos23Certificate90H8CoreHost328GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm328 : Symmetric host328 := by
  have eq : host328 = Erdos23Enumeration.matrix 8 2136499 := Erdos23Certificate90H8.padded_eq 2136499 padding328 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number328_Grams0 : (treeFast38 host328 tags328_4 + 0) = 2356135250259658413423738151820390400 := by
  rw [add_zero]
  exact ((treeFastOK38 host328 tags328_4).trans (boostFastOK38 host328 tags328_4).symm).trans halfNumber328_38

theorem number328_Grams1 : (treeFast41 host328 tags328_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host328 tags328_4).trans (boostFastOK41 host328 tags328_4).symm).trans halfNumber328_41

theorem number328_Grams2 : (symFast44 host328 tags328_2 + 0) = -98434048238532377568366656539852800 := by
  rw [add_zero]
  exact ((symFastOK44 host328 tags328_2).trans (quadFastOK44 host328 computedSymm328 tags328_2 tagOK328_2).symm).trans halfNumber328_44

theorem number328_Grams3 : (treeFast46 host328 tags328_4 + 0) = 678644855721755862152353831978721280 := by
  rw [add_zero]
  exact ((treeFastOK46 host328 tags328_4).trans (halfFastOK46 host328 tags328_4).symm).trans halfNumber328_46

theorem number328_Grams4 : (treeFast47 host328 tags328_4 + 0) = -468349588433532167070626629710028800 := by
  rw [add_zero]
  exact ((treeFastOK47 host328 tags328_4).trans (boostFastOK47 host328 tags328_4).symm).trans halfNumber328_47

theorem number328_Grams5 : (symFast48 host328 tags328_3 + 0) = -127962220394091132297992722490265600 := by
  rw [add_zero]
  exact ((symFastOK48 host328 tags328_3).trans (quadFastOK48 host328 computedSymm328 tags328_3 tagOK328_3).symm).trans halfNumber328_48

theorem number328_Grams6 : (treeFast49 host328 tags328_4 + 0) = -182093101584213342397188577257308160 := by
  rw [add_zero]
  exact ((treeFastOK49 host328 tags328_4).trans (boostFastOK49 host328 tags328_4).symm).trans halfNumber328_49

theorem number328_Grams7 : (treeFast50 host328 tags328_4 + 0) = -1774703184907696430789302440538521600 := by
  rw [add_zero]
  exact ((treeFastOK50 host328 tags328_4).trans (halfFastOK50 host328 tags328_4).symm).trans halfNumber328_50

theorem number328_Grams8 : (treeFast51 host328 tags328_4 + 0) = -138697644334668488803368359526574080 := by
  rw [add_zero]
  exact ((treeFastOK51 host328 tags328_4).trans (boostFastOK51 host328 tags328_4).symm).trans halfNumber328_51

theorem number328_Grams9 : (symFast53 host328 tags328_3 + 0) = -96512059145723542130132259587481600 := by
  rw [add_zero]
  exact ((symFastOK53 host328 tags328_3).trans (quadFastOK53 host328 computedSymm328 tags328_3 tagOK328_3).symm).trans halfNumber328_53

theorem number328_Grams10 : (symFast54 host328 tags328_3 + 0) = -1008883934209991349974878751077171200 := by
  rw [add_zero]
  exact ((symFastOK54 host328 tags328_3).trans (quadFastOK54 host328 computedSymm328 tags328_3 tagOK328_3).symm).trans halfNumber328_54

end Erdos23Certificate90H8Core
