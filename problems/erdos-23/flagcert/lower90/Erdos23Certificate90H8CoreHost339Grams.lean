import Erdos23Certificate90H8CoreHost339GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm339 : Symmetric host339 := by
  have eq : host339 = Erdos23Enumeration.matrix 8 12786099 := Erdos23Certificate90H8.padded_eq 12786099 padding339 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number339_Grams0 : (treeFast38 host339 tags339_4 + 0) = 25822469580824173750128505716295680000 := by
  rw [add_zero]
  exact ((treeFastOK38 host339 tags339_4).trans (boostFastOK38 host339 tags339_4).symm).trans halfNumber339_38

theorem number339_Grams1 : (treeFast41 host339 tags339_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host339 tags339_4).trans (boostFastOK41 host339 tags339_4).symm).trans halfNumber339_41

theorem number339_Grams2 : (symFast44 host339 tags339_2 + 0) = 1472018578323896004399664128000000000 := by
  rw [add_zero]
  exact ((symFastOK44 host339 tags339_2).trans (quadFastOK44 host339 computedSymm339 tags339_2 tagOK339_2).symm).trans halfNumber339_44

theorem number339_Grams3 : (treeFast46 host339 tags339_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK46 host339 tags339_4).trans (halfFastOK46 host339 tags339_4).symm).trans halfNumber339_46

theorem number339_Grams4 : (treeFast47 host339 tags339_4 + 0) = -13608331809639395998621667844980736000 := by
  rw [add_zero]
  exact ((treeFastOK47 host339 tags339_4).trans (boostFastOK47 host339 tags339_4).symm).trans halfNumber339_47

theorem number339_Grams5 : (symFast48 host339 tags339_3 + 0) = 0 := by
  rw [add_zero]
  exact ((symFastOK48 host339 tags339_3).trans (quadFastOK48 host339 computedSymm339 tags339_3 tagOK339_3).symm).trans halfNumber339_48

theorem number339_Grams6 : (treeFast49 host339 tags339_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK49 host339 tags339_4).trans (boostFastOK49 host339 tags339_4).symm).trans halfNumber339_49

theorem number339_Grams7 : (treeFast50 host339 tags339_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK50 host339 tags339_4).trans (halfFastOK50 host339 tags339_4).symm).trans halfNumber339_50

theorem number339_Grams8 : (treeFast51 host339 tags339_4 + 0) = 11203364585516519936202937910001561600 := by
  rw [add_zero]
  exact ((treeFastOK51 host339 tags339_4).trans (boostFastOK51 host339 tags339_4).symm).trans halfNumber339_51

theorem number339_Grams9 : (symFast53 host339 tags339_3 + 0) = 227293044956375495858691943541760000 := by
  rw [add_zero]
  exact ((symFastOK53 host339 tags339_3).trans (quadFastOK53 host339 computedSymm339 tags339_3 tagOK339_3).symm).trans halfNumber339_53

theorem number339_Grams10 : (symFast54 host339 tags339_3 + 0) = 0 := by
  rw [add_zero]
  exact ((symFastOK54 host339 tags339_3).trans (quadFastOK54 host339 computedSymm339 tags339_3 tagOK339_3).symm).trans halfNumber339_54

end Erdos23Certificate90H8Core
