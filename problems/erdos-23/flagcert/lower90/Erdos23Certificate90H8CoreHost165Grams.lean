import Erdos23Certificate90H8CoreHost165GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm165 : Symmetric host165 := by
  have eq : host165 = Erdos23Enumeration.matrix 8 25369363 := Erdos23Certificate90H8.padded_eq 25369363 padding165 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number165_Grams0 : (treeFast38 host165 tags165_4 + 0) = -789563505556966167778060100289945600 := by
  rw [add_zero]
  exact ((treeFastOK38 host165 tags165_4).trans (boostFastOK38 host165 tags165_4).symm).trans halfNumber165_38

theorem number165_Grams1 : (treeFast41 host165 tags165_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host165 tags165_4).trans (boostFastOK41 host165 tags165_4).symm).trans halfNumber165_41

theorem number165_Grams2 : (symFast44 host165 tags165_2 + 0) = 3123047977970761379214463721472000 := by
  rw [add_zero]
  exact ((symFastOK44 host165 tags165_2).trans (quadFastOK44 host165 computedSymm165 tags165_2 tagOK165_2).symm).trans halfNumber165_44

theorem number165_Grams3 : (treeFast46 host165 tags165_4 + 0) = -562317036724747937168597295432253440 := by
  rw [add_zero]
  exact ((treeFastOK46 host165 tags165_4).trans (halfFastOK46 host165 tags165_4).symm).trans halfNumber165_46

theorem number165_Grams4 : (treeFast47 host165 tags165_4 + 0) = -229328316514937422116761369677701120 := by
  rw [add_zero]
  exact ((treeFastOK47 host165 tags165_4).trans (boostFastOK47 host165 tags165_4).symm).trans halfNumber165_47

theorem number165_Grams5 : (symFast48 host165 tags165_3 + 0) = -368241112610185514456699720373657600 := by
  rw [add_zero]
  exact ((symFastOK48 host165 tags165_3).trans (quadFastOK48 host165 computedSymm165 tags165_3 tagOK165_3).symm).trans halfNumber165_48

theorem number165_Grams6 : (treeFast49 host165 tags165_4 + 0) = 30131244589276861163963358872555520 := by
  rw [add_zero]
  exact ((treeFastOK49 host165 tags165_4).trans (boostFastOK49 host165 tags165_4).symm).trans halfNumber165_49

theorem number165_Grams7 : (treeFast50 host165 tags165_4 + 0) = -859050093792830778238201424407572480 := by
  rw [add_zero]
  exact ((treeFastOK50 host165 tags165_4).trans (halfFastOK50 host165 tags165_4).symm).trans halfNumber165_50

theorem number165_Grams8 : (treeFast51 host165 tags165_4 + 0) = -346275035595299600003063645339765760 := by
  rw [add_zero]
  exact ((treeFastOK51 host165 tags165_4).trans (boostFastOK51 host165 tags165_4).symm).trans halfNumber165_51

theorem number165_Grams9 : (symFast53 host165 tags165_3 + 0) = 118415126809131120817791999881932800 := by
  rw [add_zero]
  exact ((symFastOK53 host165 tags165_3).trans (quadFastOK53 host165 computedSymm165 tags165_3 tagOK165_3).symm).trans halfNumber165_53

theorem number165_Grams10 : (symFast54 host165 tags165_3 + 0) = -301540082864697696772813818072268800 := by
  rw [add_zero]
  exact ((symFastOK54 host165 tags165_3).trans (quadFastOK54 host165 computedSymm165 tags165_3 tagOK165_3).symm).trans halfNumber165_54

end Erdos23Certificate90H8Core
