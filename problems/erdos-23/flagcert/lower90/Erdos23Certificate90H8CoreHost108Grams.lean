import Erdos23Certificate90H8CoreHost108GramsMemoPureB38B41B47B49B510
import Erdos23Certificate90H8CoreHost108GramsMemoPureB38B41B47B49B511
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

private theorem computedSymm108 : Symmetric host108 := by
  have eq : host108 = Erdos23Enumeration.matrix 8 25583891 := Erdos23Certificate90H8.padded_eq 25583891 padding108 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number108_Grams0 : (treeFast38 host108 tags108_4 + 0) = 618376531589817241438667967813550080 := by
  rw [add_zero]
  exact ((treeFastOK38 host108 tags108_4).trans (boostFastOK38 host108 tags108_4).symm).trans halfNumber108_38

theorem number108_Grams1 : (treeFast41 host108 tags108_4 + 0) = -591584814092610747353562822337351680 := by
  rw [add_zero]
  exact ((treeFastOK41 host108 tags108_4).trans (boostFastOK41 host108 tags108_4).symm).trans halfNumber108_41

theorem number108_Grams2 : (symFast44 host108 tags108_2 + 0) = -66869856308134626817689762516172800 := by
  rw [add_zero]
  exact ((symFastOK44 host108 tags108_2).trans (quadFastOK44 host108 computedSymm108 tags108_2 tagOK108_2).symm).trans halfNumber108_44

theorem number108_Grams3 : (treeFast46 host108 tags108_4 + 0) = 1681075318427994922252327446308536320 := by
  rw [add_zero]
  exact ((treeFastOK46 host108 tags108_4).trans (halfFastOK46 host108 tags108_4).symm).trans halfNumber108_46

theorem number108_Grams4 : (treeFast47 host108 tags108_4 + 0) = -94728330587921215906065010513182720 := by
  rw [add_zero]
  exact ((treeFastOK47 host108 tags108_4).trans (boostFastOK47 host108 tags108_4).symm).trans halfNumber108_47

theorem number108_Grams5 : (symFast48 host108 tags108_3 + 0) = -133635640288952335288113355878604800 := by
  rw [add_zero]
  exact ((symFastOK48 host108 tags108_3).trans (quadFastOK48 host108 computedSymm108 tags108_3 tagOK108_3).symm).trans halfNumber108_48

theorem number108_Grams6 : (treeFast49 host108 tags108_4 + 0) = 37525802370028730444787019008122880 := by
  rw [add_zero]
  exact ((treeFastOK49 host108 tags108_4).trans (boostFastOK49 host108 tags108_4).symm).trans halfNumber108_49

theorem number108_Grams7 : (treeFast50 host108 tags108_4 + 0) = 1390158901475013556054764827433861120 := by
  rw [add_zero]
  exact ((treeFastOK50 host108 tags108_4).trans (halfFastOK50 host108 tags108_4).symm).trans halfNumber108_50

theorem number108_Grams8 : (treeFast51 host108 tags108_4 + 0) = 287418736474134666681739470202920960 := by
  rw [add_zero]
  exact ((treeFastOK51 host108 tags108_4).trans (boostFastOK51 host108 tags108_4).symm).trans halfNumber108_51

theorem number108_Grams9 : (symFast53 host108 tags108_3 + 0) = 27850025761522448130209070898790400 := by
  rw [add_zero]
  exact ((symFastOK53 host108 tags108_3).trans (quadFastOK53 host108 computedSymm108 tags108_3 tagOK108_3).symm).trans halfNumber108_53

theorem number108_Grams10 : (symFast54 host108 tags108_3 + 0) = -438700449674426391178693229504102400 := by
  rw [add_zero]
  exact ((symFastOK54 host108 tags108_3).trans (quadFastOK54 host108 computedSymm108 tags108_3 tagOK108_3).symm).trans halfNumber108_54

end Erdos23Certificate90H8Core
