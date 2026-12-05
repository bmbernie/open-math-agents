import Erdos23Certificate90H8CoreHost327GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm327 : Symmetric host327 := by
  have eq : host327 = Erdos23Enumeration.matrix 8 39347 := Erdos23Certificate90H8.padded_eq 39347 padding327 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number327_Grams0 : (treeFast38 host327 tags327_4 + 0) = 1418274304886176288990397641125273600 := by
  rw [add_zero]
  exact ((treeFastOK38 host327 tags327_4).trans (boostFastOK38 host327 tags327_4).symm).trans halfNumber327_38

theorem number327_Grams1 : (treeFast41 host327 tags327_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host327 tags327_4).trans (boostFastOK41 host327 tags327_4).symm).trans halfNumber327_41

theorem number327_Grams2 : (symFast44 host327 tags327_2 + 0) = 20520095535502630246293925257216000 := by
  rw [add_zero]
  exact ((symFastOK44 host327 tags327_2).trans (quadFastOK44 host327 computedSymm327 tags327_2 tagOK327_2).symm).trans halfNumber327_44

theorem number327_Grams3 : (treeFast46 host327 tags327_4 + 0) = -123314568645716271516653851442872320 := by
  rw [add_zero]
  exact ((treeFastOK46 host327 tags327_4).trans (halfFastOK46 host327 tags327_4).symm).trans halfNumber327_46

theorem number327_Grams4 : (treeFast47 host327 tags327_4 + 0) = -196290749167222637771728316434759680 := by
  rw [add_zero]
  exact ((treeFastOK47 host327 tags327_4).trans (boostFastOK47 host327 tags327_4).symm).trans halfNumber327_47

theorem number327_Grams5 : (symFast48 host327 tags327_3 + 0) = 43173201457674876927843075240345600 := by
  rw [add_zero]
  exact ((symFastOK48 host327 tags327_3).trans (quadFastOK48 host327 computedSymm327 tags327_3 tagOK327_3).symm).trans halfNumber327_48

theorem number327_Grams6 : (treeFast49 host327 tags327_4 + 0) = 1464410722429984366252969071767285760 := by
  rw [add_zero]
  exact ((treeFastOK49 host327 tags327_4).trans (boostFastOK49 host327 tags327_4).symm).trans halfNumber327_49

theorem number327_Grams7 : (treeFast50 host327 tags327_4 + 0) = 5114388703956033265694343024353280 := by
  rw [add_zero]
  exact ((treeFastOK50 host327 tags327_4).trans (halfFastOK50 host327 tags327_4).symm).trans halfNumber327_50

theorem number327_Grams8 : (treeFast51 host327 tags327_4 + 0) = -274323822633552619430587178930626560 := by
  rw [add_zero]
  exact ((treeFastOK51 host327 tags327_4).trans (boostFastOK51 host327 tags327_4).symm).trans halfNumber327_51

theorem number327_Grams9 : (symFast53 host327 tags327_3 + 0) = 129424813798193435701008202612377600 := by
  rw [add_zero]
  exact ((symFastOK53 host327 tags327_3).trans (quadFastOK53 host327 computedSymm327 tags327_3 tagOK327_3).symm).trans halfNumber327_53

theorem number327_Grams10 : (symFast54 host327 tags327_3 + 0) = -106378594613396057448055988925235200 := by
  rw [add_zero]
  exact ((symFastOK54 host327 tags327_3).trans (quadFastOK54 host327 computedSymm327 tags327_3 tagOK327_3).symm).trans halfNumber327_54

end Erdos23Certificate90H8Core
