import Erdos23Certificate90H8CoreHost353GramsMixedPure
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

private theorem computedSymm353 : Symmetric host353 := by
  have eq : host353 = Erdos23Enumeration.matrix 8 134227379 := Erdos23Certificate90H8.padded_eq 134227379 padding353 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number353_Grams0 : (treeFast38 host353 tags353_4 + 0) = -1349827033969355716455272730567475200 := by
  rw [add_zero]
  exact ((treeFastOK38 host353 tags353_4).trans (halfFastOK38 host353 tags353_4).symm).trans halfNumber353_38

theorem number353_Grams1 : (treeFast41 host353 tags353_4 + 0) = -834506372121465180301739836790538240 := by
  rw [add_zero]
  exact ((treeFastOK41 host353 tags353_4).trans (halfFastOK41 host353 tags353_4).symm).trans halfNumber353_41

theorem number353_Grams2 : (symFast44 host353 tags353_2 + 0) = 31406811834755969101404095466700800 := by
  rw [add_zero]
  exact ((symFastOK44 host353 tags353_2).trans (quadFastOK44 host353 computedSymm353 tags353_2 tagOK353_2).symm).trans halfNumber353_44

theorem number353_Grams3 : (treeFast46 host353 tags353_4 + 0) = 861045496870179181243899079618191360 := by
  rw [add_zero]
  exact ((treeFastOK46 host353 tags353_4).trans (halfFastOK46 host353 tags353_4).symm).trans halfNumber353_46

theorem number353_Grams4 : (treeFast47 host353 tags353_4 + 0) = 477875735879948497679583826272583680 := by
  rw [add_zero]
  exact ((treeFastOK47 host353 tags353_4).trans (halfFastOK47 host353 tags353_4).symm).trans halfNumber353_47

theorem number353_Grams5 : (symFast48 host353 tags353_3 + 0) = -21258764961890156019742581997977600 := by
  rw [add_zero]
  exact ((symFastOK48 host353 tags353_3).trans (quadFastOK48 host353 computedSymm353 tags353_3 tagOK353_3).symm).trans halfNumber353_48

theorem number353_Grams6 : (treeFast49 host353 tags353_4 + 0) = 1105779608473013448183432189399121920 := by
  rw [add_zero]
  exact ((treeFastOK49 host353 tags353_4).trans (halfFastOK49 host353 tags353_4).symm).trans halfNumber353_49

theorem number353_Grams7 : (treeFast50 host353 tags353_4 + 0) = 75065126067912299557269910993551360 := by
  rw [add_zero]
  exact ((treeFastOK50 host353 tags353_4).trans (halfFastOK50 host353 tags353_4).symm).trans halfNumber353_50

theorem number353_Grams8 : (treeFast51 host353 tags353_4 + 0) = -55206273972569888310057199750287360 := by
  rw [add_zero]
  exact ((treeFastOK51 host353 tags353_4).trans (halfFastOK51 host353 tags353_4).symm).trans halfNumber353_51

theorem number353_Grams9 : (symFast53 host353 tags353_3 + 0) = 64688288810037174533444631614668800 := by
  rw [add_zero]
  exact ((symFastOK53 host353 tags353_3).trans (quadFastOK53 host353 computedSymm353 tags353_3 tagOK353_3).symm).trans halfNumber353_53

theorem number353_Grams10 : (symFast54 host353 tags353_3 + 0) = -1223961281114871198100993815969792000 := by
  rw [add_zero]
  exact ((symFastOK54 host353 tags353_3).trans (quadFastOK54 host353 computedSymm353 tags353_3 tagOK353_3).symm).trans halfNumber353_54

end Erdos23Certificate90H8Core
