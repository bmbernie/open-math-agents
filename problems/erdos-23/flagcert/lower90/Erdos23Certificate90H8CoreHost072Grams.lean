import Erdos23Certificate90H8CoreHost072GramsMixedPure
import Erdos23Certificate90H8CoreHalf38Proof
import Erdos23Certificate90H8CoreHalf41Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreHalf47Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreHalf49Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreHalf51Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8HostPadding

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core Erdos23Enumeration

private theorem computedSymm72 : Symmetric host72 := by
  have eq : host72 = Erdos23Enumeration.matrix 8 275 := Erdos23Certificate90H8.padded_eq 275 padding72 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number72_Grams0 : (treeFast38 host72 tags72_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host72 tags72_4).trans (halfFastOK38 host72 tags72_4).symm).trans halfNumber72_38

theorem number72_Grams1 : (treeFast41 host72 tags72_4 + 0) = -548991265918107125733633875686809600 := by
  rw [add_zero]
  exact ((treeFastOK41 host72 tags72_4).trans (halfFastOK41 host72 tags72_4).symm).trans halfNumber72_41

theorem number72_Grams2 : (symFast44 host72 tags72_2 + 0) = -37220309235421423145484623747481600 := by
  rw [add_zero]
  exact ((symFastOK44 host72 tags72_2).trans (quadFastOK44 host72 computedSymm72 tags72_2 tagOK72_2).symm).trans halfNumber72_44

theorem number72_Grams3 : (treeFast46 host72 tags72_4 + 0) = -3977107961614039957084580138208399360 := by
  rw [add_zero]
  exact ((treeFastOK46 host72 tags72_4).trans (halfFastOK46 host72 tags72_4).symm).trans halfNumber72_46

theorem number72_Grams4 : (treeFast47 host72 tags72_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK47 host72 tags72_4).trans (halfFastOK47 host72 tags72_4).symm).trans halfNumber72_47

theorem number72_Grams5 : (symFast48 host72 tags72_3 + 0) = -57123014238778058457471866573107200 := by
  rw [add_zero]
  exact ((symFastOK48 host72 tags72_3).trans (quadFastOK48 host72 computedSymm72 tags72_3 tagOK72_3).symm).trans halfNumber72_48

theorem number72_Grams6 : (treeFast49 host72 tags72_4 + 0) = -5815035233763253938614052493342801920 := by
  rw [add_zero]
  exact ((treeFastOK49 host72 tags72_4).trans (halfFastOK49 host72 tags72_4).symm).trans halfNumber72_49

theorem number72_Grams7 : (treeFast50 host72 tags72_4 + 0) = -215327911176904277357412233011200000 := by
  rw [add_zero]
  exact ((treeFastOK50 host72 tags72_4).trans (halfFastOK50 host72 tags72_4).symm).trans halfNumber72_50

theorem number72_Grams8 : (treeFast51 host72 tags72_4 + 0) = 40315511114620269167105577739837440 := by
  rw [add_zero]
  exact ((treeFastOK51 host72 tags72_4).trans (halfFastOK51 host72 tags72_4).symm).trans halfNumber72_51

theorem number72_Grams9 : (symFast53 host72 tags72_3 + 0) = 141795428449370598794297906544844800 := by
  rw [add_zero]
  exact ((symFastOK53 host72 tags72_3).trans (quadFastOK53 host72 computedSymm72 tags72_3 tagOK72_3).symm).trans halfNumber72_53

theorem number72_Grams10 : (symFast54 host72 tags72_3 + 0) = 29167659566385650699484087336960000 := by
  rw [add_zero]
  exact ((symFastOK54 host72 tags72_3).trans (quadFastOK54 host72 computedSymm72 tags72_3 tagOK72_3).symm).trans halfNumber72_54

end Erdos23Certificate90H8Core
