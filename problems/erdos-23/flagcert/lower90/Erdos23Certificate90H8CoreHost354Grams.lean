import Erdos23Certificate90H8CoreHost354GramsMixedPure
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

private theorem computedSymm354 : Symmetric host354 := by
  have eq : host354 = Erdos23Enumeration.matrix 8 42419 := Erdos23Certificate90H8.padded_eq 42419 padding354 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number354_Grams0 : (treeFast38 host354 tags354_4 + 0) = -212047090872637683505103604218050560 := by
  rw [add_zero]
  exact ((treeFastOK38 host354 tags354_4).trans (halfFastOK38 host354 tags354_4).symm).trans halfNumber354_38

theorem number354_Grams1 : (treeFast41 host354 tags354_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host354 tags354_4).trans (halfFastOK41 host354 tags354_4).symm).trans halfNumber354_41

theorem number354_Grams2 : (symFast44 host354 tags354_2 + 0) = 19578616128738675601461055969689600 := by
  rw [add_zero]
  exact ((symFastOK44 host354 tags354_2).trans (quadFastOK44 host354 computedSymm354 tags354_2 tagOK354_2).symm).trans halfNumber354_44

theorem number354_Grams3 : (treeFast46 host354 tags354_4 + 0) = 741006842102785885438380844083916800 := by
  rw [add_zero]
  exact ((treeFastOK46 host354 tags354_4).trans (halfFastOK46 host354 tags354_4).symm).trans halfNumber354_46

theorem number354_Grams4 : (treeFast47 host354 tags354_4 + 0) = 175834307422081582308311967971635200 := by
  rw [add_zero]
  exact ((treeFastOK47 host354 tags354_4).trans (halfFastOK47 host354 tags354_4).symm).trans halfNumber354_47

theorem number354_Grams5 : (symFast48 host354 tags354_3 + 0) = -51133909747677867441077696061235200 := by
  rw [add_zero]
  exact ((symFastOK48 host354 tags354_3).trans (quadFastOK48 host354 computedSymm354 tags354_3 tagOK354_3).symm).trans halfNumber354_48

theorem number354_Grams6 : (treeFast49 host354 tags354_4 + 0) = -237287878497023603675035254869790720 := by
  rw [add_zero]
  exact ((treeFastOK49 host354 tags354_4).trans (halfFastOK49 host354 tags354_4).symm).trans halfNumber354_49

theorem number354_Grams7 : (treeFast50 host354 tags354_4 + 0) = 475878705505419456971591958645166080 := by
  rw [add_zero]
  exact ((treeFastOK50 host354 tags354_4).trans (halfFastOK50 host354 tags354_4).symm).trans halfNumber354_50

theorem number354_Grams8 : (treeFast51 host354 tags354_4 + 0) = 839873346459359143737059746652160 := by
  rw [add_zero]
  exact ((treeFastOK51 host354 tags354_4).trans (halfFastOK51 host354 tags354_4).symm).trans halfNumber354_51

theorem number354_Grams9 : (symFast53 host354 tags354_3 + 0) = 7889080984734637272405352283136000 := by
  rw [add_zero]
  exact ((symFastOK53 host354 tags354_3).trans (quadFastOK53 host354 computedSymm354 tags354_3 tagOK354_3).symm).trans halfNumber354_53

theorem number354_Grams10 : (symFast54 host354 tags354_3 + 0) = 112802019568148057845801714561843200 := by
  rw [add_zero]
  exact ((symFastOK54 host354 tags354_3).trans (quadFastOK54 host354 computedSymm354 tags354_3 tagOK354_3).symm).trans halfNumber354_54

end Erdos23Certificate90H8Core
