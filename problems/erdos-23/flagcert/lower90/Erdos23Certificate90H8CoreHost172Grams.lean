import Erdos23Certificate90H8CoreHost172GramsMixedPure0
import Erdos23Certificate90H8CoreHost172GramsMixedPure1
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

private theorem computedSymm172 : Symmetric host172 := by
  have eq : host172 = Erdos23Enumeration.matrix 8 2398995 := Erdos23Certificate90H8.padded_eq 2398995 padding172 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number172_Grams0 : (treeFast38 host172 tags172_4 + 0) = -908791488819020165695058677206067200 := by
  rw [add_zero]
  exact ((treeFastOK38 host172 tags172_4).trans (halfFastOK38 host172 tags172_4).symm).trans halfNumber172_38

theorem number172_Grams1 : (treeFast41 host172 tags172_4 + 0) = -183513718961601742832944841496391680 := by
  rw [add_zero]
  exact ((treeFastOK41 host172 tags172_4).trans (halfFastOK41 host172 tags172_4).symm).trans halfNumber172_41

theorem number172_Grams2 : (symFast44 host172 tags172_2 + 0) = 2821094207970113059727869757030400 := by
  rw [add_zero]
  exact ((symFastOK44 host172 tags172_2).trans (quadFastOK44 host172 computedSymm172 tags172_2 tagOK172_2).symm).trans halfNumber172_44

theorem number172_Grams3 : (treeFast46 host172 tags172_4 + 0) = -191005213607033165023028727574241280 := by
  rw [add_zero]
  exact ((treeFastOK46 host172 tags172_4).trans (halfFastOK46 host172 tags172_4).symm).trans halfNumber172_46

theorem number172_Grams4 : (treeFast47 host172 tags172_4 + 0) = -21375877115092347173090435846461440 := by
  rw [add_zero]
  exact ((treeFastOK47 host172 tags172_4).trans (halfFastOK47 host172 tags172_4).symm).trans halfNumber172_47

theorem number172_Grams5 : (symFast48 host172 tags172_3 + 0) = -3257556525562409754821025586790400 := by
  rw [add_zero]
  exact ((symFastOK48 host172 tags172_3).trans (quadFastOK48 host172 computedSymm172 tags172_3 tagOK172_3).symm).trans halfNumber172_48

theorem number172_Grams6 : (treeFast49 host172 tags172_4 + 0) = 105079194332264709894830161496002560 := by
  rw [add_zero]
  exact ((treeFastOK49 host172 tags172_4).trans (halfFastOK49 host172 tags172_4).symm).trans halfNumber172_49

theorem number172_Grams7 : (treeFast50 host172 tags172_4 + 0) = 360082792986005611988587002280734720 := by
  rw [add_zero]
  exact ((treeFastOK50 host172 tags172_4).trans (halfFastOK50 host172 tags172_4).symm).trans halfNumber172_50

theorem number172_Grams8 : (treeFast51 host172 tags172_4 + 0) = 19380355700980790824089492095616000 := by
  rw [add_zero]
  exact ((treeFastOK51 host172 tags172_4).trans (halfFastOK51 host172 tags172_4).symm).trans halfNumber172_51

theorem number172_Grams9 : (symFast53 host172 tags172_3 + 0) = 44636447546537767405751828101478400 := by
  rw [add_zero]
  exact ((symFastOK53 host172 tags172_3).trans (quadFastOK53 host172 computedSymm172 tags172_3 tagOK172_3).symm).trans halfNumber172_53

theorem number172_Grams10 : (symFast54 host172 tags172_3 + 0) = 103152955839553914833359222972416000 := by
  rw [add_zero]
  exact ((symFastOK54 host172 tags172_3).trans (quadFastOK54 host172 computedSymm172 tags172_3 tagOK172_3).symm).trans halfNumber172_54

end Erdos23Certificate90H8Core
