import Erdos23Certificate90H8CoreHost249GramsMixedPure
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

private theorem computedSymm249 : Symmetric host249 := by
  have eq : host249 = Erdos23Enumeration.matrix 8 34087027 := Erdos23Certificate90H8.padded_eq 34087027 padding249 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number249_Grams0 : (treeFast38 host249 tags249_4 + 0) = 445298922984998287697332440637255680 := by
  rw [add_zero]
  exact ((treeFastOK38 host249 tags249_4).trans (halfFastOK38 host249 tags249_4).symm).trans halfNumber249_38

theorem number249_Grams1 : (treeFast41 host249 tags249_4 + 0) = 625253969786158344782078529838110720 := by
  rw [add_zero]
  exact ((treeFastOK41 host249 tags249_4).trans (halfFastOK41 host249 tags249_4).symm).trans halfNumber249_41

theorem number249_Grams2 : (symFast44 host249 tags249_2 + 0) = 78299009788055578744872001418035200 := by
  rw [add_zero]
  exact ((symFastOK44 host249 tags249_2).trans (quadFastOK44 host249 computedSymm249 tags249_2 tagOK249_2).symm).trans halfNumber249_44

theorem number249_Grams3 : (treeFast46 host249 tags249_4 + 0) = 163112073940705126930920909442252800 := by
  rw [add_zero]
  exact ((treeFastOK46 host249 tags249_4).trans (halfFastOK46 host249 tags249_4).symm).trans halfNumber249_46

theorem number249_Grams4 : (treeFast47 host249 tags249_4 + 0) = 135859694568076429114571042762649600 := by
  rw [add_zero]
  exact ((treeFastOK47 host249 tags249_4).trans (halfFastOK47 host249 tags249_4).symm).trans halfNumber249_47

theorem number249_Grams5 : (symFast48 host249 tags249_3 + 0) = 65280668452477583235911307607449600 := by
  rw [add_zero]
  exact ((symFastOK48 host249 tags249_3).trans (quadFastOK48 host249 computedSymm249 tags249_3 tagOK249_3).symm).trans halfNumber249_48

theorem number249_Grams6 : (treeFast49 host249 tags249_4 + 0) = 416119409756614155630431052984360960 := by
  rw [add_zero]
  exact ((treeFastOK49 host249 tags249_4).trans (halfFastOK49 host249 tags249_4).symm).trans halfNumber249_49

theorem number249_Grams7 : (treeFast50 host249 tags249_4 + 0) = 674790552501853315673129510375055360 := by
  rw [add_zero]
  exact ((treeFastOK50 host249 tags249_4).trans (halfFastOK50 host249 tags249_4).symm).trans halfNumber249_50

theorem number249_Grams8 : (treeFast51 host249 tags249_4 + 0) = 108415307094517573338379778229350400 := by
  rw [add_zero]
  exact ((treeFastOK51 host249 tags249_4).trans (halfFastOK51 host249 tags249_4).symm).trans halfNumber249_51

theorem number249_Grams9 : (symFast53 host249 tags249_3 + 0) = -215586952697318711000341422101760000 := by
  rw [add_zero]
  exact ((symFastOK53 host249 tags249_3).trans (quadFastOK53 host249 computedSymm249 tags249_3 tagOK249_3).symm).trans halfNumber249_53

theorem number249_Grams10 : (symFast54 host249 tags249_3 + 0) = -464721911942328664726551416458444800 := by
  rw [add_zero]
  exact ((symFastOK54 host249 tags249_3).trans (quadFastOK54 host249 computedSymm249 tags249_3 tagOK249_3).symm).trans halfNumber249_54

end Erdos23Certificate90H8Core
