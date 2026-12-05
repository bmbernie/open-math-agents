import Erdos23Certificate90H8CoreHost171GramsMixedPure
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

private theorem computedSymm171 : Symmetric host171 := by
  have eq : host171 = Erdos23Enumeration.matrix 8 301843 := Erdos23Certificate90H8.padded_eq 301843 padding171 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number171_Grams0 : (treeFast38 host171 tags171_4 + 0) = 123529044950652768845767040461271040 := by
  rw [add_zero]
  exact ((treeFastOK38 host171 tags171_4).trans (halfFastOK38 host171 tags171_4).symm).trans halfNumber171_38

theorem number171_Grams1 : (treeFast41 host171 tags171_4 + 0) = -57690988775095753183725079452794880 := by
  rw [add_zero]
  exact ((treeFastOK41 host171 tags171_4).trans (halfFastOK41 host171 tags171_4).symm).trans halfNumber171_41

theorem number171_Grams2 : (symFast44 host171 tags171_2 + 0) = 11768012830464971721765880179916800 := by
  rw [add_zero]
  exact ((symFastOK44 host171 tags171_2).trans (quadFastOK44 host171 computedSymm171 tags171_2 tagOK171_2).symm).trans halfNumber171_44

theorem number171_Grams3 : (treeFast46 host171 tags171_4 + 0) = 718489409630037837089967569134080000 := by
  rw [add_zero]
  exact ((treeFastOK46 host171 tags171_4).trans (halfFastOK46 host171 tags171_4).symm).trans halfNumber171_46

theorem number171_Grams4 : (treeFast47 host171 tags171_4 + 0) = -85670052184770516382508107673763840 := by
  rw [add_zero]
  exact ((treeFastOK47 host171 tags171_4).trans (halfFastOK47 host171 tags171_4).symm).trans halfNumber171_47

theorem number171_Grams5 : (symFast48 host171 tags171_3 + 0) = 90710309765550451180354272815616000 := by
  rw [add_zero]
  exact ((symFastOK48 host171 tags171_3).trans (quadFastOK48 host171 computedSymm171 tags171_3 tagOK171_3).symm).trans halfNumber171_48

theorem number171_Grams6 : (treeFast49 host171 tags171_4 + 0) = -803132841998836173512074845356236800 := by
  rw [add_zero]
  exact ((treeFastOK49 host171 tags171_4).trans (halfFastOK49 host171 tags171_4).symm).trans halfNumber171_49

theorem number171_Grams7 : (treeFast50 host171 tags171_4 + 0) = -436958207636140012406929867799101440 := by
  rw [add_zero]
  exact ((treeFastOK50 host171 tags171_4).trans (halfFastOK50 host171 tags171_4).symm).trans halfNumber171_50

theorem number171_Grams8 : (treeFast51 host171 tags171_4 + 0) = -46560409527585315025742872982200320 := by
  rw [add_zero]
  exact ((treeFastOK51 host171 tags171_4).trans (halfFastOK51 host171 tags171_4).symm).trans halfNumber171_51

theorem number171_Grams9 : (symFast53 host171 tags171_3 + 0) = -43922266035788228535695420957030400 := by
  rw [add_zero]
  exact ((symFastOK53 host171 tags171_3).trans (quadFastOK53 host171 computedSymm171 tags171_3 tagOK171_3).symm).trans halfNumber171_53

theorem number171_Grams10 : (symFast54 host171 tags171_3 + 0) = 384733871229396659508765116286566400 := by
  rw [add_zero]
  exact ((symFastOK54 host171 tags171_3).trans (quadFastOK54 host171 computedSymm171 tags171_3 tagOK171_3).symm).trans halfNumber171_54

end Erdos23Certificate90H8Core
