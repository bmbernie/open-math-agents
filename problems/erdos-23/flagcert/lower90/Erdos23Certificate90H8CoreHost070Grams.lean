import Erdos23Certificate90H8CoreHost070GramsMixedPure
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

private theorem computedSymm70 : Symmetric host70 := by
  have eq : host70 = Erdos23Enumeration.matrix 8 135282827 := Erdos23Certificate90H8.padded_eq 135282827 padding70 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number70_Grams0 : (treeFast38 host70 tags70_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host70 tags70_4).trans (halfFastOK38 host70 tags70_4).symm).trans halfNumber70_38

theorem number70_Grams1 : (treeFast41 host70 tags70_4 + 0) = -131251313496592309457086613429114880 := by
  rw [add_zero]
  exact ((treeFastOK41 host70 tags70_4).trans (halfFastOK41 host70 tags70_4).symm).trans halfNumber70_41

theorem number70_Grams2 : (symFast44 host70 tags70_2 + 0) = -17406824563200091530971874484224000 := by
  rw [add_zero]
  exact ((symFastOK44 host70 tags70_2).trans (quadFastOK44 host70 computedSymm70 tags70_2 tagOK70_2).symm).trans halfNumber70_44

theorem number70_Grams3 : (treeFast46 host70 tags70_4 + 0) = -399239600988956332579712265203343360 := by
  rw [add_zero]
  exact ((treeFastOK46 host70 tags70_4).trans (halfFastOK46 host70 tags70_4).symm).trans halfNumber70_46

theorem number70_Grams4 : (treeFast47 host70 tags70_4 + 0) = -4828865965053525015225875298631680 := by
  rw [add_zero]
  exact ((treeFastOK47 host70 tags70_4).trans (halfFastOK47 host70 tags70_4).symm).trans halfNumber70_47

theorem number70_Grams5 : (symFast48 host70 tags70_3 + 0) = -45862207808244889872025918005811200 := by
  rw [add_zero]
  exact ((symFastOK48 host70 tags70_3).trans (quadFastOK48 host70 computedSymm70 tags70_3 tagOK70_3).symm).trans halfNumber70_48

theorem number70_Grams6 : (treeFast49 host70 tags70_4 + 0) = -491467510773036336735597733857423360 := by
  rw [add_zero]
  exact ((treeFastOK49 host70 tags70_4).trans (halfFastOK49 host70 tags70_4).symm).trans halfNumber70_49

theorem number70_Grams7 : (treeFast50 host70 tags70_4 + 0) = 124708993775222759534754633595392000 := by
  rw [add_zero]
  exact ((treeFastOK50 host70 tags70_4).trans (halfFastOK50 host70 tags70_4).symm).trans halfNumber70_50

theorem number70_Grams8 : (treeFast51 host70 tags70_4 + 0) = -72071145788871142486195348434508800 := by
  rw [add_zero]
  exact ((treeFastOK51 host70 tags70_4).trans (halfFastOK51 host70 tags70_4).symm).trans halfNumber70_51

theorem number70_Grams9 : (symFast53 host70 tags70_3 + 0) = -114294509666461084014808674436454400 := by
  rw [add_zero]
  exact ((symFastOK53 host70 tags70_3).trans (quadFastOK53 host70 computedSymm70 tags70_3 tagOK70_3).symm).trans halfNumber70_53

theorem number70_Grams10 : (symFast54 host70 tags70_3 + 0) = -123976678071164599997663488907673600 := by
  rw [add_zero]
  exact ((symFastOK54 host70 tags70_3).trans (quadFastOK54 host70 computedSymm70 tags70_3 tagOK70_3).symm).trans halfNumber70_54

end Erdos23Certificate90H8Core
