import Erdos23Certificate90H8CoreHost350GramsMemoPure
import Erdos23Certificate90H8CoreHalf38Proof
import Erdos23Certificate90H8CoreHalf41Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreHalf47Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreHalf49Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreBoost51Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8HostPadding

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core Erdos23Enumeration

private theorem computedSymm350 : Symmetric host350 := by
  have eq : host350 = Erdos23Enumeration.matrix 8 168073651 := Erdos23Certificate90H8.padded_eq 168073651 padding350 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number350_Grams0 : (treeFast38 host350 tags350_4 + 0) = 307723853426997320738570045439221760 := by
  rw [add_zero]
  exact ((treeFastOK38 host350 tags350_4).trans (halfFastOK38 host350 tags350_4).symm).trans halfNumber350_38

theorem number350_Grams1 : (treeFast41 host350 tags350_4 + 0) = -532890201310983351537715823990906880 := by
  rw [add_zero]
  exact ((treeFastOK41 host350 tags350_4).trans (halfFastOK41 host350 tags350_4).symm).trans halfNumber350_41

theorem number350_Grams2 : (symFast44 host350 tags350_2 + 0) = 22503602192112443221813873100390400 := by
  rw [add_zero]
  exact ((symFastOK44 host350 tags350_2).trans (quadFastOK44 host350 computedSymm350 tags350_2 tagOK350_2).symm).trans halfNumber350_44

theorem number350_Grams3 : (treeFast46 host350 tags350_4 + 0) = 446072784608441615412127590054604800 := by
  rw [add_zero]
  exact ((treeFastOK46 host350 tags350_4).trans (halfFastOK46 host350 tags350_4).symm).trans halfNumber350_46

theorem number350_Grams4 : (treeFast47 host350 tags350_4 + 0) = -320025379438067536214300517360476160 := by
  rw [add_zero]
  exact ((treeFastOK47 host350 tags350_4).trans (halfFastOK47 host350 tags350_4).symm).trans halfNumber350_47

theorem number350_Grams5 : (symFast48 host350 tags350_3 + 0) = 122168771864342410819688836004044800 := by
  rw [add_zero]
  exact ((symFastOK48 host350 tags350_3).trans (quadFastOK48 host350 computedSymm350 tags350_3 tagOK350_3).symm).trans halfNumber350_48

theorem number350_Grams6 : (treeFast49 host350 tags350_4 + 0) = -1093427890181364116296264370263511040 := by
  rw [add_zero]
  exact ((treeFastOK49 host350 tags350_4).trans (halfFastOK49 host350 tags350_4).symm).trans halfNumber350_49

theorem number350_Grams7 : (treeFast50 host350 tags350_4 + 0) = -97954660508501883140227135851356160 := by
  rw [add_zero]
  exact ((treeFastOK50 host350 tags350_4).trans (halfFastOK50 host350 tags350_4).symm).trans halfNumber350_50

theorem number350_Grams8 : (treeFast51 host350 tags350_4 + 0) = -8160298583805270494286180418437120 := by
  rw [add_zero]
  exact ((treeFastOK51 host350 tags350_4).trans (boostFastOK51 host350 tags350_4).symm).trans halfNumber350_51

theorem number350_Grams9 : (symFast53 host350 tags350_3 + 0) = -167182416609714051457714786545408000 := by
  rw [add_zero]
  exact ((symFastOK53 host350 tags350_3).trans (quadFastOK53 host350 computedSymm350 tags350_3 tagOK350_3).symm).trans halfNumber350_53

theorem number350_Grams10 : (symFast54 host350 tags350_3 + 0) = 410573727798461741239625167994880000 := by
  rw [add_zero]
  exact ((symFastOK54 host350 tags350_3).trans (quadFastOK54 host350 computedSymm350 tags350_3 tagOK350_3).symm).trans halfNumber350_54

end Erdos23Certificate90H8Core
