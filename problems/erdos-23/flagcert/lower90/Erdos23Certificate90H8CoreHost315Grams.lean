import Erdos23Certificate90H8CoreHost315GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm315 : Symmetric host315 := by
  have eq : host315 = Erdos23Enumeration.matrix 8 2483 := Erdos23Certificate90H8.padded_eq 2483 padding315 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number315_Grams0 : (treeFast38 host315 tags315_4 + 0) = 795247553682082811337965453503088640 := by
  rw [add_zero]
  exact ((treeFastOK38 host315 tags315_4).trans (boostFastOK38 host315 tags315_4).symm).trans halfNumber315_38

theorem number315_Grams1 : (treeFast41 host315 tags315_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host315 tags315_4).trans (boostFastOK41 host315 tags315_4).symm).trans halfNumber315_41

theorem number315_Grams2 : (symFast44 host315 tags315_2 + 0) = -9255175082450057365784504465817600 := by
  rw [add_zero]
  exact ((symFastOK44 host315 tags315_2).trans (quadFastOK44 host315 computedSymm315 tags315_2 tagOK315_2).symm).trans halfNumber315_44

theorem number315_Grams3 : (treeFast46 host315 tags315_4 + 0) = -1042364974957356555896677403359334400 := by
  rw [add_zero]
  exact ((treeFastOK46 host315 tags315_4).trans (halfFastOK46 host315 tags315_4).symm).trans halfNumber315_46

theorem number315_Grams4 : (treeFast47 host315 tags315_4 + 0) = -98127601666934828273425485489070080 := by
  rw [add_zero]
  exact ((treeFastOK47 host315 tags315_4).trans (boostFastOK47 host315 tags315_4).symm).trans halfNumber315_47

theorem number315_Grams5 : (symFast48 host315 tags315_3 + 0) = 9869000333490987733950504425164800 := by
  rw [add_zero]
  exact ((symFastOK48 host315 tags315_3).trans (quadFastOK48 host315 computedSymm315 tags315_3 tagOK315_3).symm).trans halfNumber315_48

theorem number315_Grams6 : (treeFast49 host315 tags315_4 + 0) = 510705268610884240802196314819358720 := by
  rw [add_zero]
  exact ((treeFastOK49 host315 tags315_4).trans (boostFastOK49 host315 tags315_4).symm).trans halfNumber315_49

theorem number315_Grams7 : (treeFast50 host315 tags315_4 + 0) = 1453365586266551733007124234907586560 := by
  rw [add_zero]
  exact ((treeFastOK50 host315 tags315_4).trans (halfFastOK50 host315 tags315_4).symm).trans halfNumber315_50

theorem number315_Grams8 : (treeFast51 host315 tags315_4 + 0) = 288812735450314309040543854926842880 := by
  rw [add_zero]
  exact ((treeFastOK51 host315 tags315_4).trans (boostFastOK51 host315 tags315_4).symm).trans halfNumber315_51

theorem number315_Grams9 : (symFast53 host315 tags315_3 + 0) = 390679406312943926297468807306956800 := by
  rw [add_zero]
  exact ((symFastOK53 host315 tags315_3).trans (quadFastOK53 host315 computedSymm315 tags315_3 tagOK315_3).symm).trans halfNumber315_53

theorem number315_Grams10 : (symFast54 host315 tags315_3 + 0) = 910754428951190788023377647042560000 := by
  rw [add_zero]
  exact ((symFastOK54 host315 tags315_3).trans (quadFastOK54 host315 computedSymm315 tags315_3 tagOK315_3).symm).trans halfNumber315_54

end Erdos23Certificate90H8Core
