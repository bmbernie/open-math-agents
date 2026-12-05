import Erdos23Certificate90H8CoreHost313GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm313 : Symmetric host313 := by
  have eq : host313 = Erdos23Enumeration.matrix 8 68158899 := Erdos23Certificate90H8.padded_eq 68158899 padding313 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number313_Grams0 : (treeFast38 host313 tags313_4 + 0) = -492502951462870102851004156252139520 := by
  rw [add_zero]
  exact ((treeFastOK38 host313 tags313_4).trans (boostFastOK38 host313 tags313_4).symm).trans halfNumber313_38

theorem number313_Grams1 : (treeFast41 host313 tags313_4 + 0) = 19626009319222898313340281932881920 := by
  rw [add_zero]
  exact ((treeFastOK41 host313 tags313_4).trans (boostFastOK41 host313 tags313_4).symm).trans halfNumber313_41

theorem number313_Grams2 : (symFast44 host313 tags313_2 + 0) = 76416695603774634169565096450457600 := by
  rw [add_zero]
  exact ((symFastOK44 host313 tags313_2).trans (quadFastOK44 host313 computedSymm313 tags313_2 tagOK313_2).symm).trans halfNumber313_44

theorem number313_Grams3 : (treeFast46 host313 tags313_4 + 0) = -785599112802605236405580182998343680 := by
  rw [add_zero]
  exact ((treeFastOK46 host313 tags313_4).trans (halfFastOK46 host313 tags313_4).symm).trans halfNumber313_46

theorem number313_Grams4 : (treeFast47 host313 tags313_4 + 0) = 457064111117370015972852763008000000 := by
  rw [add_zero]
  exact ((treeFastOK47 host313 tags313_4).trans (boostFastOK47 host313 tags313_4).symm).trans halfNumber313_47

theorem number313_Grams5 : (symFast48 host313 tags313_3 + 0) = -3121548730337421596193059125555200 := by
  rw [add_zero]
  exact ((symFastOK48 host313 tags313_3).trans (quadFastOK48 host313 computedSymm313 tags313_3 tagOK313_3).symm).trans halfNumber313_48

theorem number313_Grams6 : (treeFast49 host313 tags313_4 + 0) = 977151141190965863578805188526776320 := by
  rw [add_zero]
  exact ((treeFastOK49 host313 tags313_4).trans (boostFastOK49 host313 tags313_4).symm).trans halfNumber313_49

theorem number313_Grams7 : (treeFast50 host313 tags313_4 + 0) = -481368584999740337819986510848983040 := by
  rw [add_zero]
  exact ((treeFastOK50 host313 tags313_4).trans (halfFastOK50 host313 tags313_4).symm).trans halfNumber313_50

theorem number313_Grams8 : (treeFast51 host313 tags313_4 + 0) = 21247305559004217945756297683957760 := by
  rw [add_zero]
  exact ((treeFastOK51 host313 tags313_4).trans (boostFastOK51 host313 tags313_4).symm).trans halfNumber313_51

theorem number313_Grams9 : (symFast53 host313 tags313_3 + 0) = -370872275469492545770939023475353600 := by
  rw [add_zero]
  exact ((symFastOK53 host313 tags313_3).trans (quadFastOK53 host313 computedSymm313 tags313_3 tagOK313_3).symm).trans halfNumber313_53

theorem number313_Grams10 : (symFast54 host313 tags313_3 + 0) = -342889560319478733476099714757427200 := by
  rw [add_zero]
  exact ((symFastOK54 host313 tags313_3).trans (quadFastOK54 host313 computedSymm313 tags313_3 tagOK313_3).symm).trans halfNumber313_54

end Erdos23Certificate90H8Core
