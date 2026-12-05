import Erdos23Certificate90H8CoreHost142GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm142 : Symmetric host142 := by
  have eq : host142 = Erdos23Enumeration.matrix 8 76613395 := Erdos23Certificate90H8.padded_eq 76613395 padding142 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number142_Grams0 : (treeFast38 host142 tags142_4 + 0) = 68081624327030992594392986879846400 := by
  rw [add_zero]
  exact ((treeFastOK38 host142 tags142_4).trans (boostFastOK38 host142 tags142_4).symm).trans halfNumber142_38

theorem number142_Grams1 : (treeFast41 host142 tags142_4 + 0) = -468630428810646097489288996145387520 := by
  rw [add_zero]
  exact ((treeFastOK41 host142 tags142_4).trans (boostFastOK41 host142 tags142_4).symm).trans halfNumber142_41

theorem number142_Grams2 : (symFast44 host142 tags142_2 + 0) = -11376316783819954847802040816435200 := by
  rw [add_zero]
  exact ((symFastOK44 host142 tags142_2).trans (quadFastOK44 host142 computedSymm142 tags142_2 tagOK142_2).symm).trans halfNumber142_44

theorem number142_Grams3 : (treeFast46 host142 tags142_4 + 0) = -332221766780386542657630832783441920 := by
  rw [add_zero]
  exact ((treeFastOK46 host142 tags142_4).trans (halfFastOK46 host142 tags142_4).symm).trans halfNumber142_46

theorem number142_Grams4 : (treeFast47 host142 tags142_4 + 0) = 74984508179046768764314105738383360 := by
  rw [add_zero]
  exact ((treeFastOK47 host142 tags142_4).trans (boostFastOK47 host142 tags142_4).symm).trans halfNumber142_47

theorem number142_Grams5 : (symFast48 host142 tags142_3 + 0) = -51834272528867068022077931115110400 := by
  rw [add_zero]
  exact ((symFastOK48 host142 tags142_3).trans (quadFastOK48 host142 computedSymm142 tags142_3 tagOK142_3).symm).trans halfNumber142_48

theorem number142_Grams6 : (treeFast49 host142 tags142_4 + 0) = 97517899951525529997753676819415040 := by
  rw [add_zero]
  exact ((treeFastOK49 host142 tags142_4).trans (boostFastOK49 host142 tags142_4).symm).trans halfNumber142_49

theorem number142_Grams7 : (treeFast50 host142 tags142_4 + 0) = -716387774365268805253190731161108480 := by
  rw [add_zero]
  exact ((treeFastOK50 host142 tags142_4).trans (halfFastOK50 host142 tags142_4).symm).trans halfNumber142_50

theorem number142_Grams8 : (treeFast51 host142 tags142_4 + 0) = -39519654828526846986456833023810560 := by
  rw [add_zero]
  exact ((treeFastOK51 host142 tags142_4).trans (boostFastOK51 host142 tags142_4).symm).trans halfNumber142_51

theorem number142_Grams9 : (symFast53 host142 tags142_3 + 0) = 32311843924713618177666150353510400 := by
  rw [add_zero]
  exact ((symFastOK53 host142 tags142_3).trans (quadFastOK53 host142 computedSymm142 tags142_3 tagOK142_3).symm).trans halfNumber142_53

theorem number142_Grams10 : (symFast54 host142 tags142_3 + 0) = 316372104166162631217522899116032000 := by
  rw [add_zero]
  exact ((symFastOK54 host142 tags142_3).trans (quadFastOK54 host142 computedSymm142 tags142_3 tagOK142_3).symm).trans halfNumber142_54

end Erdos23Certificate90H8Core
