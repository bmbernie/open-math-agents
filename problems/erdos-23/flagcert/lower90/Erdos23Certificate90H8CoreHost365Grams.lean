import Erdos23Certificate90H8CoreHost365GramsMixedPure0
import Erdos23Certificate90H8CoreHost365GramsMixedPure1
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

private theorem computedSymm365 : Symmetric host365 := by
  have eq : host365 = Erdos23Enumeration.matrix 8 201860531 := Erdos23Certificate90H8.padded_eq 201860531 padding365 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number365_Grams0 : (treeFast38 host365 tags365_4 + 0) = -1838636298804902074849466637923082240 := by
  rw [add_zero]
  exact ((treeFastOK38 host365 tags365_4).trans (halfFastOK38 host365 tags365_4).symm).trans halfNumber365_38

theorem number365_Grams1 : (treeFast41 host365 tags365_4 + 0) = 694279190410671677024534623693332480 := by
  rw [add_zero]
  exact ((treeFastOK41 host365 tags365_4).trans (halfFastOK41 host365 tags365_4).symm).trans halfNumber365_41

theorem number365_Grams2 : (symFast44 host365 tags365_2 + 0) = 52902577416054687446969679377203200 := by
  rw [add_zero]
  exact ((symFastOK44 host365 tags365_2).trans (quadFastOK44 host365 computedSymm365 tags365_2 tagOK365_2).symm).trans halfNumber365_44

theorem number365_Grams3 : (treeFast46 host365 tags365_4 + 0) = -1373033800873235194210452497471078400 := by
  rw [add_zero]
  exact ((treeFastOK46 host365 tags365_4).trans (halfFastOK46 host365 tags365_4).symm).trans halfNumber365_46

theorem number365_Grams4 : (treeFast47 host365 tags365_4 + 0) = -410739315781325118369595041201684480 := by
  rw [add_zero]
  exact ((treeFastOK47 host365 tags365_4).trans (halfFastOK47 host365 tags365_4).symm).trans halfNumber365_47

theorem number365_Grams5 : (symFast48 host365 tags365_3 + 0) = 66438674731838136186572064531148800 := by
  rw [add_zero]
  exact ((symFastOK48 host365 tags365_3).trans (quadFastOK48 host365 computedSymm365 tags365_3 tagOK365_3).symm).trans halfNumber365_48

theorem number365_Grams6 : (treeFast49 host365 tags365_4 + 0) = 43584065496491832875899673177702400 := by
  rw [add_zero]
  exact ((treeFastOK49 host365 tags365_4).trans (halfFastOK49 host365 tags365_4).symm).trans halfNumber365_49

theorem number365_Grams7 : (treeFast50 host365 tags365_4 + 0) = -2107819803806975396150627742450892800 := by
  rw [add_zero]
  exact ((treeFastOK50 host365 tags365_4).trans (halfFastOK50 host365 tags365_4).symm).trans halfNumber365_50

theorem number365_Grams8 : (treeFast51 host365 tags365_4 + 0) = 62188032270301898080979054158448640 := by
  rw [add_zero]
  exact ((treeFastOK51 host365 tags365_4).trans (halfFastOK51 host365 tags365_4).symm).trans halfNumber365_51

theorem number365_Grams9 : (symFast53 host365 tags365_3 + 0) = -76523781544116182222679782732390400 := by
  rw [add_zero]
  exact ((symFastOK53 host365 tags365_3).trans (quadFastOK53 host365 computedSymm365 tags365_3 tagOK365_3).symm).trans halfNumber365_53

theorem number365_Grams10 : (symFast54 host365 tags365_3 + 0) = 438989675000079023397427392125337600 := by
  rw [add_zero]
  exact ((symFastOK54 host365 tags365_3).trans (quadFastOK54 host365 computedSymm365 tags365_3 tagOK365_3).symm).trans halfNumber365_54

end Erdos23Certificate90H8Core
