import Erdos23Certificate90H8CoreHost096GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm96 : Symmetric host96 := by
  have eq : host96 = Erdos23Enumeration.matrix 8 16998675 := Erdos23Certificate90H8.padded_eq 16998675 padding96 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number96_Grams0 : (treeFast38 host96 tags96_4 + 0) = 100442857266142680710992528699822080 := by
  rw [add_zero]
  exact ((treeFastOK38 host96 tags96_4).trans (boostFastOK38 host96 tags96_4).symm).trans halfNumber96_38

theorem number96_Grams1 : (treeFast41 host96 tags96_4 + 0) = -1123587300793313514447548501580011520 := by
  rw [add_zero]
  exact ((treeFastOK41 host96 tags96_4).trans (boostFastOK41 host96 tags96_4).symm).trans halfNumber96_41

theorem number96_Grams2 : (symFast44 host96 tags96_2 + 0) = -5224435584720132843838369972224000 := by
  rw [add_zero]
  exact ((symFastOK44 host96 tags96_2).trans (quadFastOK44 host96 computedSymm96 tags96_2 tagOK96_2).symm).trans halfNumber96_44

theorem number96_Grams3 : (treeFast46 host96 tags96_4 + 0) = -746294099949442701761826948947804160 := by
  rw [add_zero]
  exact ((treeFastOK46 host96 tags96_4).trans (halfFastOK46 host96 tags96_4).symm).trans halfNumber96_46

theorem number96_Grams4 : (treeFast47 host96 tags96_4 + 0) = -140875956145640944723731928879165440 := by
  rw [add_zero]
  exact ((treeFastOK47 host96 tags96_4).trans (boostFastOK47 host96 tags96_4).symm).trans halfNumber96_47

theorem number96_Grams5 : (symFast48 host96 tags96_3 + 0) = -4929780558342713460820564619980800 := by
  rw [add_zero]
  exact ((symFastOK48 host96 tags96_3).trans (quadFastOK48 host96 computedSymm96 tags96_3 tagOK96_3).symm).trans halfNumber96_48

theorem number96_Grams6 : (treeFast49 host96 tags96_4 + 0) = -943664586480196093493132668288819200 := by
  rw [add_zero]
  exact ((treeFastOK49 host96 tags96_4).trans (boostFastOK49 host96 tags96_4).symm).trans halfNumber96_49

theorem number96_Grams7 : (treeFast50 host96 tags96_4 + 0) = -1027347191873869255438928946425487360 := by
  rw [add_zero]
  exact ((treeFastOK50 host96 tags96_4).trans (halfFastOK50 host96 tags96_4).symm).trans halfNumber96_50

theorem number96_Grams8 : (treeFast51 host96 tags96_4 + 0) = -99546487784512010333937218169646080 := by
  rw [add_zero]
  exact ((treeFastOK51 host96 tags96_4).trans (boostFastOK51 host96 tags96_4).symm).trans halfNumber96_51

theorem number96_Grams9 : (symFast53 host96 tags96_3 + 0) = -125762281336759532088931901991936000 := by
  rw [add_zero]
  exact ((symFastOK53 host96 tags96_3).trans (quadFastOK53 host96 computedSymm96 tags96_3 tagOK96_3).symm).trans halfNumber96_53

theorem number96_Grams10 : (symFast54 host96 tags96_3 + 0) = -296721392486216506040487026412748800 := by
  rw [add_zero]
  exact ((symFastOK54 host96 tags96_3).trans (quadFastOK54 host96 computedSymm96 tags96_3 tagOK96_3).symm).trans halfNumber96_54

end Erdos23Certificate90H8Core
