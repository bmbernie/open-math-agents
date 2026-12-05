import Erdos23Certificate90H8CoreHost312GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm312 : Symmetric host312 := by
  have eq : host312 = Erdos23Enumeration.matrix 8 1050035 := Erdos23Certificate90H8.padded_eq 1050035 padding312 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number312_Grams0 : (treeFast38 host312 tags312_4 + 0) = -611852176693989908645464788086108160 := by
  rw [add_zero]
  exact ((treeFastOK38 host312 tags312_4).trans (boostFastOK38 host312 tags312_4).symm).trans halfNumber312_38

theorem number312_Grams1 : (treeFast41 host312 tags312_4 + 0) = -177692606126371261042744431378309120 := by
  rw [add_zero]
  exact ((treeFastOK41 host312 tags312_4).trans (boostFastOK41 host312 tags312_4).symm).trans halfNumber312_41

theorem number312_Grams2 : (symFast44 host312 tags312_2 + 0) = 12913446237886992566545965903052800 := by
  rw [add_zero]
  exact ((symFastOK44 host312 tags312_2).trans (quadFastOK44 host312 computedSymm312 tags312_2 tagOK312_2).symm).trans halfNumber312_44

theorem number312_Grams3 : (treeFast46 host312 tags312_4 + 0) = 111849708796741888645642300739358720 := by
  rw [add_zero]
  exact ((treeFastOK46 host312 tags312_4).trans (halfFastOK46 host312 tags312_4).symm).trans halfNumber312_46

theorem number312_Grams4 : (treeFast47 host312 tags312_4 + 0) = -207456146747443866522868425760296960 := by
  rw [add_zero]
  exact ((treeFastOK47 host312 tags312_4).trans (boostFastOK47 host312 tags312_4).symm).trans halfNumber312_47

theorem number312_Grams5 : (symFast48 host312 tags312_3 + 0) = -17158145401314361003411494116812800 := by
  rw [add_zero]
  exact ((symFastOK48 host312 tags312_3).trans (quadFastOK48 host312 computedSymm312 tags312_3 tagOK312_3).symm).trans halfNumber312_48

theorem number312_Grams6 : (treeFast49 host312 tags312_4 + 0) = 1113059646870301978412847416812339200 := by
  rw [add_zero]
  exact ((treeFastOK49 host312 tags312_4).trans (boostFastOK49 host312 tags312_4).symm).trans halfNumber312_49

theorem number312_Grams7 : (treeFast50 host312 tags312_4 + 0) = -1444554538800678321997983225224601600 := by
  rw [add_zero]
  exact ((treeFastOK50 host312 tags312_4).trans (halfFastOK50 host312 tags312_4).symm).trans halfNumber312_50

theorem number312_Grams8 : (treeFast51 host312 tags312_4 + 0) = 22373212257774780402283937931002880 := by
  rw [add_zero]
  exact ((treeFastOK51 host312 tags312_4).trans (boostFastOK51 host312 tags312_4).symm).trans halfNumber312_51

theorem number312_Grams9 : (symFast53 host312 tags312_3 + 0) = -48649378630761181766465933677516800 := by
  rw [add_zero]
  exact ((symFastOK53 host312 tags312_3).trans (quadFastOK53 host312 computedSymm312 tags312_3 tagOK312_3).symm).trans halfNumber312_53

theorem number312_Grams10 : (symFast54 host312 tags312_3 + 0) = 70529711879432092831176316826419200 := by
  rw [add_zero]
  exact ((symFastOK54 host312 tags312_3).trans (quadFastOK54 host312 computedSymm312 tags312_3 tagOK312_3).symm).trans halfNumber312_54

end Erdos23Certificate90H8Core
