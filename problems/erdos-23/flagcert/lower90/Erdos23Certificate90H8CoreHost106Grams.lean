import Erdos23Certificate90H8CoreHost106GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm106 : Symmetric host106 := by
  have eq : host106 = Erdos23Enumeration.matrix 8 2515219 := Erdos23Certificate90H8.padded_eq 2515219 padding106 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number106_Grams0 : (treeFast38 host106 tags106_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host106 tags106_4).trans (boostFastOK38 host106 tags106_4).symm).trans halfNumber106_38

theorem number106_Grams1 : (treeFast41 host106 tags106_4 + 0) = 53916858860358926236396275995351040 := by
  rw [add_zero]
  exact ((treeFastOK41 host106 tags106_4).trans (boostFastOK41 host106 tags106_4).symm).trans halfNumber106_41

theorem number106_Grams2 : (symFast44 host106 tags106_2 + 0) = -7977397504917577846479148774195200 := by
  rw [add_zero]
  exact ((symFastOK44 host106 tags106_2).trans (quadFastOK44 host106 computedSymm106 tags106_2 tagOK106_2).symm).trans halfNumber106_44

theorem number106_Grams3 : (treeFast46 host106 tags106_4 + 0) = -657526268613622907164412960886435840 := by
  rw [add_zero]
  exact ((treeFastOK46 host106 tags106_4).trans (halfFastOK46 host106 tags106_4).symm).trans halfNumber106_46

theorem number106_Grams4 : (treeFast47 host106 tags106_4 + 0) = -97880627785130532635129641387376640 := by
  rw [add_zero]
  exact ((treeFastOK47 host106 tags106_4).trans (boostFastOK47 host106 tags106_4).symm).trans halfNumber106_47

theorem number106_Grams5 : (symFast48 host106 tags106_3 + 0) = -16348374109818515021772477757132800 := by
  rw [add_zero]
  exact ((symFastOK48 host106 tags106_3).trans (quadFastOK48 host106 computedSymm106 tags106_3 tagOK106_3).symm).trans halfNumber106_48

theorem number106_Grams6 : (treeFast49 host106 tags106_4 + 0) = -310916101105150161945899896319201280 := by
  rw [add_zero]
  exact ((treeFastOK49 host106 tags106_4).trans (boostFastOK49 host106 tags106_4).symm).trans halfNumber106_49

theorem number106_Grams7 : (treeFast50 host106 tags106_4 + 0) = 175078400337568251296718358774394880 := by
  rw [add_zero]
  exact ((treeFastOK50 host106 tags106_4).trans (halfFastOK50 host106 tags106_4).symm).trans halfNumber106_50

theorem number106_Grams8 : (treeFast51 host106 tags106_4 + 0) = -29514795971486893757449351697064960 := by
  rw [add_zero]
  exact ((treeFastOK51 host106 tags106_4).trans (boostFastOK51 host106 tags106_4).symm).trans halfNumber106_51

theorem number106_Grams9 : (symFast53 host106 tags106_3 + 0) = -47308465462651142194808418908160000 := by
  rw [add_zero]
  exact ((symFastOK53 host106 tags106_3).trans (quadFastOK53 host106 computedSymm106 tags106_3 tagOK106_3).symm).trans halfNumber106_53

theorem number106_Grams10 : (symFast54 host106 tags106_3 + 0) = 31985228287329824991944881225728000 := by
  rw [add_zero]
  exact ((symFastOK54 host106 tags106_3).trans (quadFastOK54 host106 computedSymm106 tags106_3 tagOK106_3).symm).trans halfNumber106_54

end Erdos23Certificate90H8Core
