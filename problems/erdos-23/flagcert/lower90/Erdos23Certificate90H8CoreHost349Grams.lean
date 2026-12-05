import Erdos23Certificate90H8CoreHost349GramsMemoPureB51
import Erdos23Certificate90H8CoreHalf38Proof
import Erdos23Certificate90H8CoreHalf41Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreHalf47Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreHalf49Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreBoost51Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8HostPadding

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core Erdos23Enumeration

private theorem computedSymm349 : Symmetric host349 := by
  have eq : host349 = Erdos23Enumeration.matrix 8 138713523 := Erdos23Certificate90H8.padded_eq 138713523 padding349 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number349_Grams0 : (treeFast38 host349 tags349_4 + 0) = -315663981007847380181353784941332480 := by
  rw [add_zero]
  exact ((treeFastOK38 host349 tags349_4).trans (halfFastOK38 host349 tags349_4).symm).trans halfNumber349_38

theorem number349_Grams1 : (treeFast41 host349 tags349_4 + 0) = 291710879008241231215057800105308160 := by
  rw [add_zero]
  exact ((treeFastOK41 host349 tags349_4).trans (halfFastOK41 host349 tags349_4).symm).trans halfNumber349_41

theorem number349_Grams2 : (symFast44 host349 tags349_2 + 0) = 268585044902220925276558678425600 := by
  rw [add_zero]
  exact ((symFastOK44 host349 tags349_2).trans (quadFastOK44 host349 computedSymm349 tags349_2 tagOK349_2).symm).trans halfNumber349_44

theorem number349_Grams3 : (treeFast46 host349 tags349_4 + 0) = -353385029608475904792586829183569920 := by
  rw [add_zero]
  exact ((treeFastOK46 host349 tags349_4).trans (halfFastOK46 host349 tags349_4).symm).trans halfNumber349_46

theorem number349_Grams4 : (treeFast47 host349 tags349_4 + 0) = -30634953248541542094113556747264000 := by
  rw [add_zero]
  exact ((treeFastOK47 host349 tags349_4).trans (halfFastOK47 host349 tags349_4).symm).trans halfNumber349_47

theorem number349_Grams5 : (symFast48 host349 tags349_3 + 0) = 314973328477531613222685500096256000 := by
  rw [add_zero]
  exact ((symFastOK48 host349 tags349_3).trans (quadFastOK48 host349 computedSymm349 tags349_3 tagOK349_3).symm).trans halfNumber349_48

theorem number349_Grams6 : (treeFast49 host349 tags349_4 + 0) = 325162434123217981193172649315246080 := by
  rw [add_zero]
  exact ((treeFastOK49 host349 tags349_4).trans (halfFastOK49 host349 tags349_4).symm).trans halfNumber349_49

theorem number349_Grams7 : (treeFast50 host349 tags349_4 + 0) = -1047910290458055746978934445878190080 := by
  rw [add_zero]
  exact ((treeFastOK50 host349 tags349_4).trans (halfFastOK50 host349 tags349_4).symm).trans halfNumber349_50

theorem number349_Grams8 : (treeFast51 host349 tags349_4 + 0) = 90269567576617125955342562955079680 := by
  rw [add_zero]
  exact ((treeFastOK51 host349 tags349_4).trans (boostFastOK51 host349 tags349_4).symm).trans halfNumber349_51

theorem number349_Grams9 : (symFast53 host349 tags349_3 + 0) = 244258635283245520925173019817984000 := by
  rw [add_zero]
  exact ((symFastOK53 host349 tags349_3).trans (quadFastOK53 host349 computedSymm349 tags349_3 tagOK349_3).symm).trans halfNumber349_53

theorem number349_Grams10 : (symFast54 host349 tags349_3 + 0) = 29143503928220661804349763636428800 := by
  rw [add_zero]
  exact ((symFastOK54 host349 tags349_3).trans (quadFastOK54 host349 computedSymm349 tags349_3 tagOK349_3).symm).trans halfNumber349_54

end Erdos23Certificate90H8Core
