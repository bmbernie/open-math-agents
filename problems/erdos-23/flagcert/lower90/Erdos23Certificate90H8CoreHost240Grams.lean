import Erdos23Certificate90H8CoreHost240GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm240 : Symmetric host240 := by
  have eq : host240 = Erdos23Enumeration.matrix 8 16910451 := Erdos23Certificate90H8.padded_eq 16910451 padding240 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number240_Grams0 : (treeFast38 host240 tags240_4 + 0) = 2268767370404845965468131754272686080 := by
  rw [add_zero]
  exact ((treeFastOK38 host240 tags240_4).trans (boostFastOK38 host240 tags240_4).symm).trans halfNumber240_38

theorem number240_Grams1 : (treeFast41 host240 tags240_4 + 0) = 716084016541030494526251501619200000 := by
  rw [add_zero]
  exact ((treeFastOK41 host240 tags240_4).trans (boostFastOK41 host240 tags240_4).symm).trans halfNumber240_41

theorem number240_Grams2 : (symFast44 host240 tags240_2 + 0) = 159125558257435639386887059518259200 := by
  rw [add_zero]
  exact ((symFastOK44 host240 tags240_2).trans (quadFastOK44 host240 computedSymm240 tags240_2 tagOK240_2).symm).trans halfNumber240_44

theorem number240_Grams3 : (treeFast46 host240 tags240_4 + 0) = 474961581978439807023695811748823040 := by
  rw [add_zero]
  exact ((treeFastOK46 host240 tags240_4).trans (halfFastOK46 host240 tags240_4).symm).trans halfNumber240_46

theorem number240_Grams4 : (treeFast47 host240 tags240_4 + 0) = 19879565420021652749993085519052800 := by
  rw [add_zero]
  exact ((treeFastOK47 host240 tags240_4).trans (boostFastOK47 host240 tags240_4).symm).trans halfNumber240_47

theorem number240_Grams5 : (symFast48 host240 tags240_3 + 0) = 394256180557861140733981725424435200 := by
  rw [add_zero]
  exact ((symFastOK48 host240 tags240_3).trans (quadFastOK48 host240 computedSymm240 tags240_3 tagOK240_3).symm).trans halfNumber240_48

theorem number240_Grams6 : (treeFast49 host240 tags240_4 + 0) = -1072829817768485843247215908972707840 := by
  rw [add_zero]
  exact ((treeFastOK49 host240 tags240_4).trans (boostFastOK49 host240 tags240_4).symm).trans halfNumber240_49

theorem number240_Grams7 : (treeFast50 host240 tags240_4 + 0) = -1321426439408390824515743446650716160 := by
  rw [add_zero]
  exact ((treeFastOK50 host240 tags240_4).trans (halfFastOK50 host240 tags240_4).symm).trans halfNumber240_50

theorem number240_Grams8 : (treeFast51 host240 tags240_4 + 0) = -371122089095769685639570250631659520 := by
  rw [add_zero]
  exact ((treeFastOK51 host240 tags240_4).trans (boostFastOK51 host240 tags240_4).symm).trans halfNumber240_51

theorem number240_Grams9 : (symFast53 host240 tags240_3 + 0) = 169328485085631874353704233733529600 := by
  rw [add_zero]
  exact ((symFastOK53 host240 tags240_3).trans (quadFastOK53 host240 computedSymm240 tags240_3 tagOK240_3).symm).trans halfNumber240_53

theorem number240_Grams10 : (symFast54 host240 tags240_3 + 0) = 114245739306093121294283935698124800 := by
  rw [add_zero]
  exact ((symFastOK54 host240 tags240_3).trans (quadFastOK54 host240 computedSymm240 tags240_3 tagOK240_3).symm).trans halfNumber240_54

end Erdos23Certificate90H8Core
