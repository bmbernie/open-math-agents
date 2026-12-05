import Erdos23Certificate90H8CoreHost356GramsMixedPure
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

private theorem computedSymm356 : Symmetric host356 := by
  have eq : host356 = Erdos23Enumeration.matrix 8 4236723 := Erdos23Certificate90H8.padded_eq 4236723 padding356 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number356_Grams0 : (treeFast38 host356 tags356_4 + 0) = -142379246612008546224465332677017600 := by
  rw [add_zero]
  exact ((treeFastOK38 host356 tags356_4).trans (halfFastOK38 host356 tags356_4).symm).trans halfNumber356_38

theorem number356_Grams1 : (treeFast41 host356 tags356_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host356 tags356_4).trans (halfFastOK41 host356 tags356_4).symm).trans halfNumber356_41

theorem number356_Grams2 : (symFast44 host356 tags356_2 + 0) = -33386593429730033911967754859315200 := by
  rw [add_zero]
  exact ((symFastOK44 host356 tags356_2).trans (quadFastOK44 host356 computedSymm356 tags356_2 tagOK356_2).symm).trans halfNumber356_44

theorem number356_Grams3 : (treeFast46 host356 tags356_4 + 0) = 62028139623778996235876135867719680 := by
  rw [add_zero]
  exact ((treeFastOK46 host356 tags356_4).trans (halfFastOK46 host356 tags356_4).symm).trans halfNumber356_46

theorem number356_Grams4 : (treeFast47 host356 tags356_4 + 0) = -439762958777327468557237652007137280 := by
  rw [add_zero]
  exact ((treeFastOK47 host356 tags356_4).trans (halfFastOK47 host356 tags356_4).symm).trans halfNumber356_47

theorem number356_Grams5 : (symFast48 host356 tags356_3 + 0) = -77961353439254820253666043404492800 := by
  rw [add_zero]
  exact ((symFastOK48 host356 tags356_3).trans (quadFastOK48 host356 computedSymm356 tags356_3 tagOK356_3).symm).trans halfNumber356_48

theorem number356_Grams6 : (treeFast49 host356 tags356_4 + 0) = 629969716005311688076216574581063680 := by
  rw [add_zero]
  exact ((treeFastOK49 host356 tags356_4).trans (halfFastOK49 host356 tags356_4).symm).trans halfNumber356_49

theorem number356_Grams7 : (treeFast50 host356 tags356_4 + 0) = 154134778092239491064376782241669120 := by
  rw [add_zero]
  exact ((treeFastOK50 host356 tags356_4).trans (halfFastOK50 host356 tags356_4).symm).trans halfNumber356_50

theorem number356_Grams8 : (treeFast51 host356 tags356_4 + 0) = 70772549325879753008581696162406400 := by
  rw [add_zero]
  exact ((treeFastOK51 host356 tags356_4).trans (halfFastOK51 host356 tags356_4).symm).trans halfNumber356_51

theorem number356_Grams9 : (symFast53 host356 tags356_3 + 0) = -103718898036068060071234833316761600 := by
  rw [add_zero]
  exact ((symFastOK53 host356 tags356_3).trans (quadFastOK53 host356 computedSymm356 tags356_3 tagOK356_3).symm).trans halfNumber356_53

theorem number356_Grams10 : (symFast54 host356 tags356_3 + 0) = -264887735595832605909729120229785600 := by
  rw [add_zero]
  exact ((symFastOK54 host356 tags356_3).trans (quadFastOK54 host356 computedSymm356 tags356_3 tagOK356_3).symm).trans halfNumber356_54

end Erdos23Certificate90H8Core
