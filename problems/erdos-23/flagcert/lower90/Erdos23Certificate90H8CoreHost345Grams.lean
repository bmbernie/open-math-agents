import Erdos23Certificate90H8CoreHost345GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm345 : Symmetric host345 := by
  have eq : host345 = Erdos23Enumeration.matrix 8 33855923 := Erdos23Certificate90H8.padded_eq 33855923 padding345 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number345_Grams0 : (treeFast38 host345 tags345_4 + 0) = 1014894398497641285036811511024271360 := by
  rw [add_zero]
  exact ((treeFastOK38 host345 tags345_4).trans (boostFastOK38 host345 tags345_4).symm).trans halfNumber345_38

theorem number345_Grams1 : (treeFast41 host345 tags345_4 + 0) = 275183486231557467280582608594001920 := by
  rw [add_zero]
  exact ((treeFastOK41 host345 tags345_4).trans (boostFastOK41 host345 tags345_4).symm).trans halfNumber345_41

theorem number345_Grams2 : (symFast44 host345 tags345_2 + 0) = 25711983812017247613753649972838400 := by
  rw [add_zero]
  exact ((symFastOK44 host345 tags345_2).trans (quadFastOK44 host345 computedSymm345 tags345_2 tagOK345_2).symm).trans halfNumber345_44

theorem number345_Grams3 : (treeFast46 host345 tags345_4 + 0) = 1310331160964597958799189817321410560 := by
  rw [add_zero]
  exact ((treeFastOK46 host345 tags345_4).trans (halfFastOK46 host345 tags345_4).symm).trans halfNumber345_46

theorem number345_Grams4 : (treeFast47 host345 tags345_4 + 0) = 74517584015371017337930374684487680 := by
  rw [add_zero]
  exact ((treeFastOK47 host345 tags345_4).trans (boostFastOK47 host345 tags345_4).symm).trans halfNumber345_47

theorem number345_Grams5 : (symFast48 host345 tags345_3 + 0) = -44241160286924491003761706852147200 := by
  rw [add_zero]
  exact ((symFastOK48 host345 tags345_3).trans (quadFastOK48 host345 computedSymm345 tags345_3 tagOK345_3).symm).trans halfNumber345_48

theorem number345_Grams6 : (treeFast49 host345 tags345_4 + 0) = 1335465831776095940691252715755540480 := by
  rw [add_zero]
  exact ((treeFastOK49 host345 tags345_4).trans (boostFastOK49 host345 tags345_4).symm).trans halfNumber345_49

theorem number345_Grams7 : (treeFast50 host345 tags345_4 + 0) = 778967173430431193120886579790356480 := by
  rw [add_zero]
  exact ((treeFastOK50 host345 tags345_4).trans (halfFastOK50 host345 tags345_4).symm).trans halfNumber345_50

theorem number345_Grams8 : (treeFast51 host345 tags345_4 + 0) = 56436662810998335918291547239106560 := by
  rw [add_zero]
  exact ((treeFastOK51 host345 tags345_4).trans (boostFastOK51 host345 tags345_4).symm).trans halfNumber345_51

theorem number345_Grams9 : (symFast53 host345 tags345_3 + 0) = -85674362242130653406291479833753600 := by
  rw [add_zero]
  exact ((symFastOK53 host345 tags345_3).trans (quadFastOK53 host345 computedSymm345 tags345_3 tagOK345_3).symm).trans halfNumber345_53

theorem number345_Grams10 : (symFast54 host345 tags345_3 + 0) = -428808518190189503396209171877068800 := by
  rw [add_zero]
  exact ((symFastOK54 host345 tags345_3).trans (quadFastOK54 host345 computedSymm345 tags345_3 tagOK345_3).symm).trans halfNumber345_54

end Erdos23Certificate90H8Core
