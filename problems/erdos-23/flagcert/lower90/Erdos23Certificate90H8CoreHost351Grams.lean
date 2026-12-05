import Erdos23Certificate90H8CoreHost351GramsMemoPure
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

private theorem computedSymm351 : Symmetric host351 := by
  have eq : host351 = Erdos23Enumeration.matrix 8 235182515 := Erdos23Certificate90H8.padded_eq 235182515 padding351 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number351_Grams0 : (treeFast38 host351 tags351_4 + 0) = -2133195530258497201631811945581322240 := by
  rw [add_zero]
  exact ((treeFastOK38 host351 tags351_4).trans (halfFastOK38 host351 tags351_4).symm).trans halfNumber351_38

theorem number351_Grams1 : (treeFast41 host351 tags351_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host351 tags351_4).trans (halfFastOK41 host351 tags351_4).symm).trans halfNumber351_41

theorem number351_Grams2 : (symFast44 host351 tags351_2 + 0) = 73010471282235537826180975460352000 := by
  rw [add_zero]
  exact ((symFastOK44 host351 tags351_2).trans (quadFastOK44 host351 computedSymm351 tags351_2 tagOK351_2).symm).trans halfNumber351_44

theorem number351_Grams3 : (treeFast46 host351 tags351_4 + 0) = -972594466731691000519152306567168000 := by
  rw [add_zero]
  exact ((treeFastOK46 host351 tags351_4).trans (halfFastOK46 host351 tags351_4).symm).trans halfNumber351_46

theorem number351_Grams4 : (treeFast47 host351 tags351_4 + 0) = -434056424182293629016436447454330880 := by
  rw [add_zero]
  exact ((treeFastOK47 host351 tags351_4).trans (halfFastOK47 host351 tags351_4).symm).trans halfNumber351_47

theorem number351_Grams5 : (symFast48 host351 tags351_3 + 0) = 313920493581911356562799201940684800 := by
  rw [add_zero]
  exact ((symFastOK48 host351 tags351_3).trans (quadFastOK48 host351 computedSymm351 tags351_3 tagOK351_3).symm).trans halfNumber351_48

theorem number351_Grams6 : (treeFast49 host351 tags351_4 + 0) = 80732944979450230548387307056168960 := by
  rw [add_zero]
  exact ((treeFastOK49 host351 tags351_4).trans (halfFastOK49 host351 tags351_4).symm).trans halfNumber351_49

theorem number351_Grams7 : (treeFast50 host351 tags351_4 + 0) = -448300849656943362792441832365588480 := by
  rw [add_zero]
  exact ((treeFastOK50 host351 tags351_4).trans (halfFastOK50 host351 tags351_4).symm).trans halfNumber351_50

theorem number351_Grams8 : (treeFast51 host351 tags351_4 + 0) = 28137912479472671426588638945935360 := by
  rw [add_zero]
  exact ((treeFastOK51 host351 tags351_4).trans (boostFastOK51 host351 tags351_4).symm).trans halfNumber351_51

theorem number351_Grams9 : (symFast53 host351 tags351_3 + 0) = -39702854182536197009807727274905600 := by
  rw [add_zero]
  exact ((symFastOK53 host351 tags351_3).trans (quadFastOK53 host351 computedSymm351 tags351_3 tagOK351_3).symm).trans halfNumber351_53

theorem number351_Grams10 : (symFast54 host351 tags351_3 + 0) = 623453252382244388619246894730444800 := by
  rw [add_zero]
  exact ((symFastOK54 host351 tags351_3).trans (quadFastOK54 host351 computedSymm351 tags351_3 tagOK351_3).symm).trans halfNumber351_54

end Erdos23Certificate90H8Core
