import Erdos23Certificate90H8CoreHost323GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm323 : Symmetric host323 := by
  have eq : host323 = Erdos23Enumeration.matrix 8 68159923 := Erdos23Certificate90H8.padded_eq 68159923 padding323 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number323_Grams0 : (treeFast38 host323 tags323_4 + 0) = 643255793744158790630154609531586560 := by
  rw [add_zero]
  exact ((treeFastOK38 host323 tags323_4).trans (boostFastOK38 host323 tags323_4).symm).trans halfNumber323_38

theorem number323_Grams1 : (treeFast41 host323 tags323_4 + 0) = -22971184826150973704982137344512000 := by
  rw [add_zero]
  exact ((treeFastOK41 host323 tags323_4).trans (boostFastOK41 host323 tags323_4).symm).trans halfNumber323_41

theorem number323_Grams2 : (symFast44 host323 tags323_2 + 0) = 39427355659078151708960057868288000 := by
  rw [add_zero]
  exact ((symFastOK44 host323 tags323_2).trans (quadFastOK44 host323 computedSymm323 tags323_2 tagOK323_2).symm).trans halfNumber323_44

theorem number323_Grams3 : (treeFast46 host323 tags323_4 + 0) = 2008361051221018427282318277916016640 := by
  rw [add_zero]
  exact ((treeFastOK46 host323 tags323_4).trans (halfFastOK46 host323 tags323_4).symm).trans halfNumber323_46

theorem number323_Grams4 : (treeFast47 host323 tags323_4 + 0) = 536499687433992155398535409552384000 := by
  rw [add_zero]
  exact ((treeFastOK47 host323 tags323_4).trans (boostFastOK47 host323 tags323_4).symm).trans halfNumber323_47

theorem number323_Grams5 : (symFast48 host323 tags323_3 + 0) = -1755919361001752132203964243404800 := by
  rw [add_zero]
  exact ((symFastOK48 host323 tags323_3).trans (quadFastOK48 host323 computedSymm323 tags323_3 tagOK323_3).symm).trans halfNumber323_48

theorem number323_Grams6 : (treeFast49 host323 tags323_4 + 0) = 1066235736896651286307911442347048960 := by
  rw [add_zero]
  exact ((treeFastOK49 host323 tags323_4).trans (boostFastOK49 host323 tags323_4).symm).trans halfNumber323_49

theorem number323_Grams7 : (treeFast50 host323 tags323_4 + 0) = 367863086868194574205243404414566400 := by
  rw [add_zero]
  exact ((treeFastOK50 host323 tags323_4).trans (halfFastOK50 host323 tags323_4).symm).trans halfNumber323_50

theorem number323_Grams8 : (treeFast51 host323 tags323_4 + 0) = -151139965406590520905208152421560320 := by
  rw [add_zero]
  exact ((treeFastOK51 host323 tags323_4).trans (boostFastOK51 host323 tags323_4).symm).trans halfNumber323_51

theorem number323_Grams9 : (symFast53 host323 tags323_3 + 0) = -133379916925667400349665142341888000 := by
  rw [add_zero]
  exact ((symFastOK53 host323 tags323_3).trans (quadFastOK53 host323 computedSymm323 tags323_3 tagOK323_3).symm).trans halfNumber323_53

theorem number323_Grams10 : (symFast54 host323 tags323_3 + 0) = -939880443465386529235950419627212800 := by
  rw [add_zero]
  exact ((symFastOK54 host323 tags323_3).trans (quadFastOK54 host323 computedSymm323 tags323_3 tagOK323_3).symm).trans halfNumber323_54

end Erdos23Certificate90H8Core
