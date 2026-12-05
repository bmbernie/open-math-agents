import Erdos23Certificate90H8CoreHost362GramsMixedPure0
import Erdos23Certificate90H8CoreHost362GramsMixedPure1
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

private theorem computedSymm362 : Symmetric host362 := by
  have eq : host362 = Erdos23Enumeration.matrix 8 34088371 := Erdos23Certificate90H8.padded_eq 34088371 padding362 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number362_Grams0 : (treeFast38 host362 tags362_4 + 0) = -193411865338465529957883867724492800 := by
  rw [add_zero]
  exact ((treeFastOK38 host362 tags362_4).trans (halfFastOK38 host362 tags362_4).symm).trans halfNumber362_38

theorem number362_Grams1 : (treeFast41 host362 tags362_4 + 0) = 304201226555483503392483646412759040 := by
  rw [add_zero]
  exact ((treeFastOK41 host362 tags362_4).trans (halfFastOK41 host362 tags362_4).symm).trans halfNumber362_41

theorem number362_Grams2 : (symFast44 host362 tags362_2 + 0) = 58761648076393448307495326298931200 := by
  rw [add_zero]
  exact ((symFastOK44 host362 tags362_2).trans (quadFastOK44 host362 computedSymm362 tags362_2 tagOK362_2).symm).trans halfNumber362_44

theorem number362_Grams3 : (treeFast46 host362 tags362_4 + 0) = -223257943169455666261179391228846080 := by
  rw [add_zero]
  exact ((treeFastOK46 host362 tags362_4).trans (halfFastOK46 host362 tags362_4).symm).trans halfNumber362_46

theorem number362_Grams4 : (treeFast47 host362 tags362_4 + 0) = -343980436742170513790992658604195840 := by
  rw [add_zero]
  exact ((treeFastOK47 host362 tags362_4).trans (halfFastOK47 host362 tags362_4).symm).trans halfNumber362_47

theorem number362_Grams5 : (symFast48 host362 tags362_3 + 0) = 86479422274401176540352570277478400 := by
  rw [add_zero]
  exact ((symFastOK48 host362 tags362_3).trans (quadFastOK48 host362 computedSymm362 tags362_3 tagOK362_3).symm).trans halfNumber362_48

theorem number362_Grams6 : (treeFast49 host362 tags362_4 + 0) = 633605611305319840275199625684459520 := by
  rw [add_zero]
  exact ((treeFastOK49 host362 tags362_4).trans (halfFastOK49 host362 tags362_4).symm).trans halfNumber362_49

theorem number362_Grams7 : (treeFast50 host362 tags362_4 + 0) = 1290019995956365820209071998936432640 := by
  rw [add_zero]
  exact ((treeFastOK50 host362 tags362_4).trans (halfFastOK50 host362 tags362_4).symm).trans halfNumber362_50

theorem number362_Grams8 : (treeFast51 host362 tags362_4 + 0) = 80681780256377164492201959269068800 := by
  rw [add_zero]
  exact ((treeFastOK51 host362 tags362_4).trans (halfFastOK51 host362 tags362_4).symm).trans halfNumber362_51

theorem number362_Grams9 : (symFast53 host362 tags362_3 + 0) = -520194514903293977435610143618457600 := by
  rw [add_zero]
  exact ((symFastOK53 host362 tags362_3).trans (quadFastOK53 host362 computedSymm362 tags362_3 tagOK362_3).symm).trans halfNumber362_53

theorem number362_Grams10 : (symFast54 host362 tags362_3 + 0) = -96004686971212598765752371412992000 := by
  rw [add_zero]
  exact ((symFastOK54 host362 tags362_3).trans (quadFastOK54 host362 computedSymm362 tags362_3 tagOK362_3).symm).trans halfNumber362_54

end Erdos23Certificate90H8Core
