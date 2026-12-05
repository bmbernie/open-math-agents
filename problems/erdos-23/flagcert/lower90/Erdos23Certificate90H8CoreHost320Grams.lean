import Erdos23Certificate90H8CoreHost320GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm320 : Symmetric host320 := by
  have eq : host320 = Erdos23Enumeration.matrix 8 133555 := Erdos23Certificate90H8.padded_eq 133555 padding320 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number320_Grams0 : (treeFast38 host320 tags320_4 + 0) = 369689996490896834491441069751408640 := by
  rw [add_zero]
  exact ((treeFastOK38 host320 tags320_4).trans (boostFastOK38 host320 tags320_4).symm).trans halfNumber320_38

theorem number320_Grams1 : (treeFast41 host320 tags320_4 + 0) = 401236382030550863335256139667660800 := by
  rw [add_zero]
  exact ((treeFastOK41 host320 tags320_4).trans (boostFastOK41 host320 tags320_4).symm).trans halfNumber320_41

theorem number320_Grams2 : (symFast44 host320 tags320_2 + 0) = 4424316617718165437541448217395200 := by
  rw [add_zero]
  exact ((symFastOK44 host320 tags320_2).trans (quadFastOK44 host320 computedSymm320 tags320_2 tagOK320_2).symm).trans halfNumber320_44

theorem number320_Grams3 : (treeFast46 host320 tags320_4 + 0) = 631573634087276682188300068406845440 := by
  rw [add_zero]
  exact ((treeFastOK46 host320 tags320_4).trans (halfFastOK46 host320 tags320_4).symm).trans halfNumber320_46

theorem number320_Grams4 : (treeFast47 host320 tags320_4 + 0) = -137190159991762048395148850772295680 := by
  rw [add_zero]
  exact ((treeFastOK47 host320 tags320_4).trans (boostFastOK47 host320 tags320_4).symm).trans halfNumber320_47

theorem number320_Grams5 : (symFast48 host320 tags320_3 + 0) = -62960186077399148648953655851315200 := by
  rw [add_zero]
  exact ((symFastOK48 host320 tags320_3).trans (quadFastOK48 host320 computedSymm320 tags320_3 tagOK320_3).symm).trans halfNumber320_48

theorem number320_Grams6 : (treeFast49 host320 tags320_4 + 0) = 1288811370383471005376619996891095040 := by
  rw [add_zero]
  exact ((treeFastOK49 host320 tags320_4).trans (boostFastOK49 host320 tags320_4).symm).trans halfNumber320_49

theorem number320_Grams7 : (treeFast50 host320 tags320_4 + 0) = -1475814643854625030082767323047608320 := by
  rw [add_zero]
  exact ((treeFastOK50 host320 tags320_4).trans (halfFastOK50 host320 tags320_4).symm).trans halfNumber320_50

theorem number320_Grams8 : (treeFast51 host320 tags320_4 + 0) = -56494822048020962821635172457886720 := by
  rw [add_zero]
  exact ((treeFastOK51 host320 tags320_4).trans (boostFastOK51 host320 tags320_4).symm).trans halfNumber320_51

theorem number320_Grams9 : (symFast53 host320 tags320_3 + 0) = 144105515780078997828095083605964800 := by
  rw [add_zero]
  exact ((symFastOK53 host320 tags320_3).trans (quadFastOK53 host320 computedSymm320 tags320_3 tagOK320_3).symm).trans halfNumber320_53

theorem number320_Grams10 : (symFast54 host320 tags320_3 + 0) = 399754939802140468207124051587891200 := by
  rw [add_zero]
  exact ((symFastOK54 host320 tags320_3).trans (quadFastOK54 host320 computedSymm320 tags320_3 tagOK320_3).symm).trans halfNumber320_54

end Erdos23Certificate90H8Core
