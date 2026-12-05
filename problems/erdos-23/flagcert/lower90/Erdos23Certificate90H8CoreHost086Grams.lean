import Erdos23Certificate90H8CoreHost086GramsMixedPure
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

private theorem computedSymm86 : Symmetric host86 := by
  have eq : host86 = Erdos23Enumeration.matrix 8 4251923 := Erdos23Certificate90H8.padded_eq 4251923 padding86 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number86_Grams0 : (treeFast38 host86 tags86_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host86 tags86_4).trans (halfFastOK38 host86 tags86_4).symm).trans halfNumber86_38

theorem number86_Grams1 : (treeFast41 host86 tags86_4 + 0) = 745852041827760978275952070910545920 := by
  rw [add_zero]
  exact ((treeFastOK41 host86 tags86_4).trans (halfFastOK41 host86 tags86_4).symm).trans halfNumber86_41

theorem number86_Grams2 : (symFast44 host86 tags86_2 + 0) = -10491188524789770577889518200422400 := by
  rw [add_zero]
  exact ((symFastOK44 host86 tags86_2).trans (quadFastOK44 host86 computedSymm86 tags86_2 tagOK86_2).symm).trans halfNumber86_44

theorem number86_Grams3 : (treeFast46 host86 tags86_4 + 0) = 61964978251693371675042512115302400 := by
  rw [add_zero]
  exact ((treeFastOK46 host86 tags86_4).trans (halfFastOK46 host86 tags86_4).symm).trans halfNumber86_46

theorem number86_Grams4 : (treeFast47 host86 tags86_4 + 0) = -17098250401463110887051358744657920 := by
  rw [add_zero]
  exact ((treeFastOK47 host86 tags86_4).trans (halfFastOK47 host86 tags86_4).symm).trans halfNumber86_47

theorem number86_Grams5 : (symFast48 host86 tags86_3 + 0) = 19163151194716931451377247598694400 := by
  rw [add_zero]
  exact ((symFastOK48 host86 tags86_3).trans (quadFastOK48 host86 computedSymm86 tags86_3 tagOK86_3).symm).trans halfNumber86_48

theorem number86_Grams6 : (treeFast49 host86 tags86_4 + 0) = -386801660141898936808743950352814080 := by
  rw [add_zero]
  exact ((treeFastOK49 host86 tags86_4).trans (halfFastOK49 host86 tags86_4).symm).trans halfNumber86_49

theorem number86_Grams7 : (treeFast50 host86 tags86_4 + 0) = -213877472456119616725761748663603200 := by
  rw [add_zero]
  exact ((treeFastOK50 host86 tags86_4).trans (halfFastOK50 host86 tags86_4).symm).trans halfNumber86_50

theorem number86_Grams8 : (treeFast51 host86 tags86_4 + 0) = 31800252897681602267152028549160960 := by
  rw [add_zero]
  exact ((treeFastOK51 host86 tags86_4).trans (halfFastOK51 host86 tags86_4).symm).trans halfNumber86_51

theorem number86_Grams9 : (symFast53 host86 tags86_3 + 0) = -101985313731358678859338578390528000 := by
  rw [add_zero]
  exact ((symFastOK53 host86 tags86_3).trans (quadFastOK53 host86 computedSymm86 tags86_3 tagOK86_3).symm).trans halfNumber86_53

theorem number86_Grams10 : (symFast54 host86 tags86_3 + 0) = 119002412683650240409439114507059200 := by
  rw [add_zero]
  exact ((symFastOK54 host86 tags86_3).trans (quadFastOK54 host86 computedSymm86 tags86_3 tagOK86_3).symm).trans halfNumber86_54

end Erdos23Certificate90H8Core
