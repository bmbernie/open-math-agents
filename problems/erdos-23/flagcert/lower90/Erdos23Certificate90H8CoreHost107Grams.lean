import Erdos23Certificate90H8CoreHost107GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm107 : Symmetric host107 := by
  have eq : host107 = Erdos23Enumeration.matrix 8 8806675 := Erdos23Certificate90H8.padded_eq 8806675 padding107 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number107_Grams0 : (treeFast38 host107 tags107_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host107 tags107_4).trans (boostFastOK38 host107 tags107_4).symm).trans halfNumber107_38

theorem number107_Grams1 : (treeFast41 host107 tags107_4 + 0) = -43372400104961904470746345142353920 := by
  rw [add_zero]
  exact ((treeFastOK41 host107 tags107_4).trans (boostFastOK41 host107 tags107_4).symm).trans halfNumber107_41

theorem number107_Grams2 : (symFast44 host107 tags107_2 + 0) = -61888861727676475413222886244352000 := by
  rw [add_zero]
  exact ((symFastOK44 host107 tags107_2).trans (quadFastOK44 host107 computedSymm107 tags107_2 tagOK107_2).symm).trans halfNumber107_44

theorem number107_Grams3 : (treeFast46 host107 tags107_4 + 0) = 107277609609576434886440757417492480 := by
  rw [add_zero]
  exact ((treeFastOK46 host107 tags107_4).trans (halfFastOK46 host107 tags107_4).symm).trans halfNumber107_46

theorem number107_Grams4 : (treeFast47 host107 tags107_4 + 0) = -97561128861135121596808585702748160 := by
  rw [add_zero]
  exact ((treeFastOK47 host107 tags107_4).trans (boostFastOK47 host107 tags107_4).symm).trans halfNumber107_47

theorem number107_Grams5 : (symFast48 host107 tags107_3 + 0) = 4559703263683442329766083011993600 := by
  rw [add_zero]
  exact ((symFastOK48 host107 tags107_3).trans (quadFastOK48 host107 computedSymm107 tags107_3 tagOK107_3).symm).trans halfNumber107_48

theorem number107_Grams6 : (treeFast49 host107 tags107_4 + 0) = 157684422857273239102842916028989440 := by
  rw [add_zero]
  exact ((treeFastOK49 host107 tags107_4).trans (boostFastOK49 host107 tags107_4).symm).trans halfNumber107_49

theorem number107_Grams7 : (treeFast50 host107 tags107_4 + 0) = 434951301590592795186010504299048960 := by
  rw [add_zero]
  exact ((treeFastOK50 host107 tags107_4).trans (halfFastOK50 host107 tags107_4).symm).trans halfNumber107_50

theorem number107_Grams8 : (treeFast51 host107 tags107_4 + 0) = -18777302837949303469755461575111680 := by
  rw [add_zero]
  exact ((treeFastOK51 host107 tags107_4).trans (boostFastOK51 host107 tags107_4).symm).trans halfNumber107_51

theorem number107_Grams9 : (symFast53 host107 tags107_3 + 0) = -37566541424871034731309682654156800 := by
  rw [add_zero]
  exact ((symFastOK53 host107 tags107_3).trans (quadFastOK53 host107 computedSymm107 tags107_3 tagOK107_3).symm).trans halfNumber107_53

theorem number107_Grams10 : (symFast54 host107 tags107_3 + 0) = -231772816518556092460920324204134400 := by
  rw [add_zero]
  exact ((symFastOK54 host107 tags107_3).trans (quadFastOK54 host107 computedSymm107 tags107_3 tagOK107_3).symm).trans halfNumber107_54

end Erdos23Certificate90H8Core
