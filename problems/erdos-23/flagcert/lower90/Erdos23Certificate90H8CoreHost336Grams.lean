import Erdos23Certificate90H8CoreHost336GramsMemoPureB38B41B47B49B510
import Erdos23Certificate90H8CoreHost336GramsMemoPureB38B41B47B49B511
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

private theorem computedSymm336 : Symmetric host336 := by
  have eq : host336 = Erdos23Enumeration.matrix 8 203187 := Erdos23Certificate90H8.padded_eq 203187 padding336 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number336_Grams0 : (treeFast38 host336 tags336_4 + 0) = -8434799005179001020212305757564928000 := by
  rw [add_zero]
  exact ((treeFastOK38 host336 tags336_4).trans (boostFastOK38 host336 tags336_4).symm).trans halfNumber336_38

theorem number336_Grams1 : (treeFast41 host336 tags336_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host336 tags336_4).trans (boostFastOK41 host336 tags336_4).symm).trans halfNumber336_41

theorem number336_Grams2 : (symFast44 host336 tags336_2 + 0) = 39302887711274715436265428549632000 := by
  rw [add_zero]
  exact ((symFastOK44 host336 tags336_2).trans (quadFastOK44 host336 computedSymm336 tags336_2 tagOK336_2).symm).trans halfNumber336_44

theorem number336_Grams3 : (treeFast46 host336 tags336_4 + 0) = 5635508476272963551989528432379904000 := by
  rw [add_zero]
  exact ((treeFastOK46 host336 tags336_4).trans (halfFastOK46 host336 tags336_4).symm).trans halfNumber336_46

theorem number336_Grams4 : (treeFast47 host336 tags336_4 + 0) = -387785706776332030076625910082764800 := by
  rw [add_zero]
  exact ((treeFastOK47 host336 tags336_4).trans (boostFastOK47 host336 tags336_4).symm).trans halfNumber336_47

theorem number336_Grams5 : (symFast48 host336 tags336_3 + 0) = 0 := by
  rw [add_zero]
  exact ((symFastOK48 host336 tags336_3).trans (quadFastOK48 host336 computedSymm336 tags336_3 tagOK336_3).symm).trans halfNumber336_48

theorem number336_Grams6 : (treeFast49 host336 tags336_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK49 host336 tags336_4).trans (boostFastOK49 host336 tags336_4).symm).trans halfNumber336_49

theorem number336_Grams7 : (treeFast50 host336 tags336_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK50 host336 tags336_4).trans (halfFastOK50 host336 tags336_4).symm).trans halfNumber336_50

theorem number336_Grams8 : (treeFast51 host336 tags336_4 + 0) = 814150190576224755964532507228928000 := by
  rw [add_zero]
  exact ((treeFastOK51 host336 tags336_4).trans (boostFastOK51 host336 tags336_4).symm).trans halfNumber336_51

theorem number336_Grams9 : (symFast53 host336 tags336_3 + 0) = 547876719605936999296749417071616000 := by
  rw [add_zero]
  exact ((symFastOK53 host336 tags336_3).trans (quadFastOK53 host336 computedSymm336 tags336_3 tagOK336_3).symm).trans halfNumber336_53

theorem number336_Grams10 : (symFast54 host336 tags336_3 + 0) = 19414307277171592396601781288960000 := by
  rw [add_zero]
  exact ((symFastOK54 host336 tags336_3).trans (quadFastOK54 host336 computedSymm336 tags336_3 tagOK336_3).symm).trans halfNumber336_54

end Erdos23Certificate90H8Core
