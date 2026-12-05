import Erdos23Certificate90H8CoreHost303GramsMemoPureB38B41B47B49B51
import Erdos23Certificate90H8CoreBoost38Proof
import Erdos23Certificate90H8CoreBoost41Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreBoost47Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreBoost49Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreBoost51Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8HostPadding

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core Erdos23Enumeration

private theorem computedSymm303 : Symmetric host303 := by
  have eq : host303 = Erdos23Enumeration.matrix 8 66995 := Erdos23Certificate90H8.padded_eq 66995 padding303 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number303_Grams0 : (treeFast38 host303 tags303_4 + 0) = 15410547114070134792416487047608320 := by
  rw [add_zero]
  exact ((treeFastOK38 host303 tags303_4).trans (boostFastOK38 host303 tags303_4).symm).trans halfNumber303_38

theorem number303_Grams1 : (treeFast41 host303 tags303_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host303 tags303_4).trans (boostFastOK41 host303 tags303_4).symm).trans halfNumber303_41

theorem number303_Grams2 : (symFast44 host303 tags303_2 + 0) = 37548274394375609754189151272960000 := by
  rw [add_zero]
  exact ((symFastOK44 host303 tags303_2).trans (quadFastOK44 host303 computedSymm303 tags303_2 tagOK303_2).symm).trans halfNumber303_44

theorem number303_Grams3 : (treeFast46 host303 tags303_4 + 0) = -538501127810155612513552045295677440 := by
  rw [add_zero]
  exact ((treeFastOK46 host303 tags303_4).trans (halfFastOK46 host303 tags303_4).symm).trans halfNumber303_46

theorem number303_Grams4 : (treeFast47 host303 tags303_4 + 0) = -6833806374712327890085692274145280 := by
  rw [add_zero]
  exact ((treeFastOK47 host303 tags303_4).trans (boostFastOK47 host303 tags303_4).symm).trans halfNumber303_47

theorem number303_Grams5 : (symFast48 host303 tags303_3 + 0) = 105027092286913492765959320979609600 := by
  rw [add_zero]
  exact ((symFastOK48 host303 tags303_3).trans (quadFastOK48 host303 computedSymm303 tags303_3 tagOK303_3).symm).trans halfNumber303_48

theorem number303_Grams6 : (treeFast49 host303 tags303_4 + 0) = 465794203077126814120802737624166400 := by
  rw [add_zero]
  exact ((treeFastOK49 host303 tags303_4).trans (boostFastOK49 host303 tags303_4).symm).trans halfNumber303_49

theorem number303_Grams7 : (treeFast50 host303 tags303_4 + 0) = 340370950284294999030087978091806720 := by
  rw [add_zero]
  exact ((treeFastOK50 host303 tags303_4).trans (halfFastOK50 host303 tags303_4).symm).trans halfNumber303_50

theorem number303_Grams8 : (treeFast51 host303 tags303_4 + 0) = -174564949668732998437034272793687040 := by
  rw [add_zero]
  exact ((treeFastOK51 host303 tags303_4).trans (boostFastOK51 host303 tags303_4).symm).trans halfNumber303_51

theorem number303_Grams9 : (symFast53 host303 tags303_3 + 0) = 41386495813439074540307778888806400 := by
  rw [add_zero]
  exact ((symFastOK53 host303 tags303_3).trans (quadFastOK53 host303 computedSymm303 tags303_3 tagOK303_3).symm).trans halfNumber303_53

theorem number303_Grams10 : (symFast54 host303 tags303_3 + 0) = 123103022986334493183229104763699200 := by
  rw [add_zero]
  exact ((symFastOK54 host303 tags303_3).trans (quadFastOK54 host303 computedSymm303 tags303_3 tagOK303_3).symm).trans halfNumber303_54

end Erdos23Certificate90H8Core
