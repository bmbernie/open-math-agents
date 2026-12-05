import Erdos23Certificate90H8CoreHost076GramsMixedPure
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

private theorem computedSymm76 : Symmetric host76 := by
  have eq : host76 = Erdos23Enumeration.matrix 8 201859347 := Erdos23Certificate90H8.padded_eq 201859347 padding76 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number76_Grams0 : (treeFast38 host76 tags76_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host76 tags76_4).trans (halfFastOK38 host76 tags76_4).symm).trans halfNumber76_38

theorem number76_Grams1 : (treeFast41 host76 tags76_4 + 0) = -2212666742936021454655690011635220480 := by
  rw [add_zero]
  exact ((treeFastOK41 host76 tags76_4).trans (halfFastOK41 host76 tags76_4).symm).trans halfNumber76_41

theorem number76_Grams2 : (symFast44 host76 tags76_2 + 0) = -183379445795937854924817037000704000 := by
  rw [add_zero]
  exact ((symFastOK44 host76 tags76_2).trans (quadFastOK44 host76 computedSymm76 tags76_2 tagOK76_2).symm).trans halfNumber76_44

theorem number76_Grams3 : (treeFast46 host76 tags76_4 + 0) = 228830907212994915794031559815168000 := by
  rw [add_zero]
  exact ((treeFastOK46 host76 tags76_4).trans (halfFastOK46 host76 tags76_4).symm).trans halfNumber76_46

theorem number76_Grams4 : (treeFast47 host76 tags76_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK47 host76 tags76_4).trans (halfFastOK47 host76 tags76_4).symm).trans halfNumber76_47

theorem number76_Grams5 : (symFast48 host76 tags76_3 + 0) = -254115540095334776878789830419251200 := by
  rw [add_zero]
  exact ((symFastOK48 host76 tags76_3).trans (quadFastOK48 host76 computedSymm76 tags76_3 tagOK76_3).symm).trans halfNumber76_48

theorem number76_Grams6 : (treeFast49 host76 tags76_4 + 0) = -1348723331649024089897043530265231360 := by
  rw [add_zero]
  exact ((treeFastOK49 host76 tags76_4).trans (halfFastOK49 host76 tags76_4).symm).trans halfNumber76_49

theorem number76_Grams7 : (treeFast50 host76 tags76_4 + 0) = -200121248725463389076012654229749760 := by
  rw [add_zero]
  exact ((treeFastOK50 host76 tags76_4).trans (halfFastOK50 host76 tags76_4).symm).trans halfNumber76_50

theorem number76_Grams8 : (treeFast51 host76 tags76_4 + 0) = 124540450646252687696891202358763520 := by
  rw [add_zero]
  exact ((treeFastOK51 host76 tags76_4).trans (halfFastOK51 host76 tags76_4).symm).trans halfNumber76_51

theorem number76_Grams9 : (symFast53 host76 tags76_3 + 0) = 224751368380791783134809292090572800 := by
  rw [add_zero]
  exact ((symFastOK53 host76 tags76_3).trans (quadFastOK53 host76 computedSymm76 tags76_3 tagOK76_3).symm).trans halfNumber76_53

theorem number76_Grams10 : (symFast54 host76 tags76_3 + 0) = 358893448056047292374690806549708800 := by
  rw [add_zero]
  exact ((symFastOK54 host76 tags76_3).trans (quadFastOK54 host76 computedSymm76 tags76_3 tagOK76_3).symm).trans halfNumber76_54

end Erdos23Certificate90H8Core
