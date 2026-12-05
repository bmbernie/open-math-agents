import Erdos23Certificate90H8CoreHost099GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm99 : Symmetric host99 := by
  have eq : host99 = Erdos23Enumeration.matrix 8 50553107 := Erdos23Certificate90H8.padded_eq 50553107 padding99 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number99_Grams0 : (treeFast38 host99 tags99_4 + 0) = -350392407362699404725296913994629120 := by
  rw [add_zero]
  exact ((treeFastOK38 host99 tags99_4).trans (boostFastOK38 host99 tags99_4).symm).trans halfNumber99_38

theorem number99_Grams1 : (treeFast41 host99 tags99_4 + 0) = -2950240914830231856877731102107320320 := by
  rw [add_zero]
  exact ((treeFastOK41 host99 tags99_4).trans (boostFastOK41 host99 tags99_4).symm).trans halfNumber99_41

theorem number99_Grams2 : (symFast44 host99 tags99_2 + 0) = -3978991404172890766008008736768000 := by
  rw [add_zero]
  exact ((symFastOK44 host99 tags99_2).trans (quadFastOK44 host99 computedSymm99 tags99_2 tagOK99_2).symm).trans halfNumber99_44

theorem number99_Grams3 : (treeFast46 host99 tags99_4 + 0) = -1378035743813320812734987768556011520 := by
  rw [add_zero]
  exact ((treeFastOK46 host99 tags99_4).trans (halfFastOK46 host99 tags99_4).symm).trans halfNumber99_46

theorem number99_Grams4 : (treeFast47 host99 tags99_4 + 0) = -489826759777271128741862655428198400 := by
  rw [add_zero]
  exact ((treeFastOK47 host99 tags99_4).trans (boostFastOK47 host99 tags99_4).symm).trans halfNumber99_47

theorem number99_Grams5 : (symFast48 host99 tags99_3 + 0) = -83203432162698569683875909669273600 := by
  rw [add_zero]
  exact ((symFastOK48 host99 tags99_3).trans (quadFastOK48 host99 computedSymm99 tags99_3 tagOK99_3).symm).trans halfNumber99_48

theorem number99_Grams6 : (treeFast49 host99 tags99_4 + 0) = -166048286880091028459572002391326720 := by
  rw [add_zero]
  exact ((treeFastOK49 host99 tags99_4).trans (boostFastOK49 host99 tags99_4).symm).trans halfNumber99_49

theorem number99_Grams7 : (treeFast50 host99 tags99_4 + 0) = -2259080065944296562405039532577095680 := by
  rw [add_zero]
  exact ((treeFastOK50 host99 tags99_4).trans (halfFastOK50 host99 tags99_4).symm).trans halfNumber99_50

theorem number99_Grams8 : (treeFast51 host99 tags99_4 + 0) = 33599609363319707820377339124019200 := by
  rw [add_zero]
  exact ((treeFastOK51 host99 tags99_4).trans (boostFastOK51 host99 tags99_4).symm).trans halfNumber99_51

theorem number99_Grams9 : (symFast53 host99 tags99_3 + 0) = 45907478904945964120181799647846400 := by
  rw [add_zero]
  exact ((symFastOK53 host99 tags99_3).trans (quadFastOK53 host99 computedSymm99 tags99_3 tagOK99_3).symm).trans halfNumber99_53

theorem number99_Grams10 : (symFast54 host99 tags99_3 + 0) = -328304915632060254036491538412339200 := by
  rw [add_zero]
  exact ((symFastOK54 host99 tags99_3).trans (quadFastOK54 host99 computedSymm99 tags99_3 tagOK99_3).symm).trans halfNumber99_54

end Erdos23Certificate90H8Core
