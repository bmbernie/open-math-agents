import Erdos23Certificate90H8CoreHost173GramsMixedPure0
import Erdos23Certificate90H8CoreHost173GramsMixedPure1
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

private theorem computedSymm173 : Symmetric host173 := by
  have eq : host173 = Erdos23Enumeration.matrix 8 8690451 := Erdos23Certificate90H8.padded_eq 8690451 padding173 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number173_Grams0 : (treeFast38 host173 tags173_4 + 0) = 240642146546232431702721568592440320 := by
  rw [add_zero]
  exact ((treeFastOK38 host173 tags173_4).trans (halfFastOK38 host173 tags173_4).symm).trans halfNumber173_38

theorem number173_Grams1 : (treeFast41 host173 tags173_4 + 0) = 17841440159162568797839497909642240 := by
  rw [add_zero]
  exact ((treeFastOK41 host173 tags173_4).trans (halfFastOK41 host173 tags173_4).symm).trans halfNumber173_41

theorem number173_Grams2 : (symFast44 host173 tags173_2 + 0) = 13557077528489423422905652745011200 := by
  rw [add_zero]
  exact ((symFastOK44 host173 tags173_2).trans (quadFastOK44 host173 computedSymm173 tags173_2 tagOK173_2).symm).trans halfNumber173_44

theorem number173_Grams3 : (treeFast46 host173 tags173_4 + 0) = 293210207005008729546630864922152960 := by
  rw [add_zero]
  exact ((treeFastOK46 host173 tags173_4).trans (halfFastOK46 host173 tags173_4).symm).trans halfNumber173_46

theorem number173_Grams4 : (treeFast47 host173 tags173_4 + 0) = -62925096229487797683944125001164800 := by
  rw [add_zero]
  exact ((treeFastOK47 host173 tags173_4).trans (halfFastOK47 host173 tags173_4).symm).trans halfNumber173_47

theorem number173_Grams5 : (symFast48 host173 tags173_3 + 0) = 41990437953366685684008020544153600 := by
  rw [add_zero]
  exact ((symFastOK48 host173 tags173_3).trans (quadFastOK48 host173 computedSymm173 tags173_3 tagOK173_3).symm).trans halfNumber173_48

theorem number173_Grams6 : (treeFast49 host173 tags173_4 + 0) = 24658300026823325897406796570460160 := by
  rw [add_zero]
  exact ((treeFastOK49 host173 tags173_4).trans (halfFastOK49 host173 tags173_4).symm).trans halfNumber173_49

theorem number173_Grams7 : (treeFast50 host173 tags173_4 + 0) = -152501003272755584332153237191720960 := by
  rw [add_zero]
  exact ((treeFastOK50 host173 tags173_4).trans (halfFastOK50 host173 tags173_4).symm).trans halfNumber173_50

theorem number173_Grams8 : (treeFast51 host173 tags173_4 + 0) = 32589214212548485965112978741455360 := by
  rw [add_zero]
  exact ((treeFastOK51 host173 tags173_4).trans (halfFastOK51 host173 tags173_4).symm).trans halfNumber173_51

theorem number173_Grams9 : (symFast53 host173 tags173_3 + 0) = 57734281638631637023620788038656000 := by
  rw [add_zero]
  exact ((symFastOK53 host173 tags173_3).trans (quadFastOK53 host173 computedSymm173 tags173_3 tagOK173_3).symm).trans halfNumber173_53

theorem number173_Grams10 : (symFast54 host173 tags173_3 + 0) = -146815585418983716239775591673036800 := by
  rw [add_zero]
  exact ((symFastOK54 host173 tags173_3).trans (quadFastOK54 host173 computedSymm173 tags173_3 tagOK173_3).symm).trans halfNumber173_54

end Erdos23Certificate90H8Core
