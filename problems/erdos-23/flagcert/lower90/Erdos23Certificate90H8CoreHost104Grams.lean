import Erdos23Certificate90H8CoreHost104GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm104 : Symmetric host104 := by
  have eq : host104 = Erdos23Enumeration.matrix 8 136536339 := Erdos23Certificate90H8.padded_eq 136536339 padding104 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number104_Grams0 : (treeFast38 host104 tags104_4 + 0) = -826069701212789236307760782628311040 := by
  rw [add_zero]
  exact ((treeFastOK38 host104 tags104_4).trans (boostFastOK38 host104 tags104_4).symm).trans halfNumber104_38

theorem number104_Grams1 : (treeFast41 host104 tags104_4 + 0) = -35521150264581364525455860248289280 := by
  rw [add_zero]
  exact ((treeFastOK41 host104 tags104_4).trans (boostFastOK41 host104 tags104_4).symm).trans halfNumber104_41

theorem number104_Grams2 : (symFast44 host104 tags104_2 + 0) = -16678906279395063561491371986124800 := by
  rw [add_zero]
  exact ((symFastOK44 host104 tags104_2).trans (quadFastOK44 host104 computedSymm104 tags104_2 tagOK104_2).symm).trans halfNumber104_44

theorem number104_Grams3 : (treeFast46 host104 tags104_4 + 0) = 868223519534300315628330925023559680 := by
  rw [add_zero]
  exact ((treeFastOK46 host104 tags104_4).trans (halfFastOK46 host104 tags104_4).symm).trans halfNumber104_46

theorem number104_Grams4 : (treeFast47 host104 tags104_4 + 0) = 179392739524473678233559472942817280 := by
  rw [add_zero]
  exact ((treeFastOK47 host104 tags104_4).trans (boostFastOK47 host104 tags104_4).symm).trans halfNumber104_47

theorem number104_Grams5 : (symFast48 host104 tags104_3 + 0) = 40581303732704942575658556315033600 := by
  rw [add_zero]
  exact ((symFastOK48 host104 tags104_3).trans (quadFastOK48 host104 computedSymm104 tags104_3 tagOK104_3).symm).trans halfNumber104_48

theorem number104_Grams6 : (treeFast49 host104 tags104_4 + 0) = 131654930903783442565184388013424640 := by
  rw [add_zero]
  exact ((treeFastOK49 host104 tags104_4).trans (boostFastOK49 host104 tags104_4).symm).trans halfNumber104_49

theorem number104_Grams7 : (treeFast50 host104 tags104_4 + 0) = -534518893562035657511064852461813760 := by
  rw [add_zero]
  exact ((treeFastOK50 host104 tags104_4).trans (halfFastOK50 host104 tags104_4).symm).trans halfNumber104_50

theorem number104_Grams8 : (treeFast51 host104 tags104_4 + 0) = 734628485397961114048066472524800 := by
  rw [add_zero]
  exact ((treeFastOK51 host104 tags104_4).trans (boostFastOK51 host104 tags104_4).symm).trans halfNumber104_51

theorem number104_Grams9 : (symFast53 host104 tags104_3 + 0) = -50371279912757274818302594040371200 := by
  rw [add_zero]
  exact ((symFastOK53 host104 tags104_3).trans (quadFastOK53 host104 computedSymm104 tags104_3 tagOK104_3).symm).trans halfNumber104_53

theorem number104_Grams10 : (symFast54 host104 tags104_3 + 0) = 415461260957304341577830211757670400 := by
  rw [add_zero]
  exact ((symFastOK54 host104 tags104_3).trans (quadFastOK54 host104 computedSymm104 tags104_3 tagOK104_3).symm).trans halfNumber104_54

end Erdos23Certificate90H8Core
