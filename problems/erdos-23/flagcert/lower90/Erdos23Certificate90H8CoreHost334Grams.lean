import Erdos23Certificate90H8CoreHost334GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm334 : Symmetric host334 := by
  have eq : host334 = Erdos23Enumeration.matrix 8 8460723 := Erdos23Certificate90H8.padded_eq 8460723 padding334 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number334_Grams0 : (treeFast38 host334 tags334_4 + 0) = -657843359872340913695990372684021760 := by
  rw [add_zero]
  exact ((treeFastOK38 host334 tags334_4).trans (boostFastOK38 host334 tags334_4).symm).trans halfNumber334_38

theorem number334_Grams1 : (treeFast41 host334 tags334_4 + 0) = 1290395133685271283595497165739622400 := by
  rw [add_zero]
  exact ((treeFastOK41 host334 tags334_4).trans (boostFastOK41 host334 tags334_4).symm).trans halfNumber334_41

theorem number334_Grams2 : (symFast44 host334 tags334_2 + 0) = -22229132785285616291332703040307200 := by
  rw [add_zero]
  exact ((symFastOK44 host334 tags334_2).trans (quadFastOK44 host334 computedSymm334 tags334_2 tagOK334_2).symm).trans halfNumber334_44

theorem number334_Grams3 : (treeFast46 host334 tags334_4 + 0) = -799851150288517070941612389511004160 := by
  rw [add_zero]
  exact ((treeFastOK46 host334 tags334_4).trans (halfFastOK46 host334 tags334_4).symm).trans halfNumber334_46

theorem number334_Grams4 : (treeFast47 host334 tags334_4 + 0) = -64618871287239903307297034691624960 := by
  rw [add_zero]
  exact ((treeFastOK47 host334 tags334_4).trans (boostFastOK47 host334 tags334_4).symm).trans halfNumber334_47

theorem number334_Grams5 : (symFast48 host334 tags334_3 + 0) = -1117777366452860226635884836655104000 := by
  rw [add_zero]
  exact ((symFastOK48 host334 tags334_3).trans (quadFastOK48 host334 computedSymm334 tags334_3 tagOK334_3).symm).trans halfNumber334_48

theorem number334_Grams6 : (treeFast49 host334 tags334_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK49 host334 tags334_4).trans (boostFastOK49 host334 tags334_4).symm).trans halfNumber334_49

theorem number334_Grams7 : (treeFast50 host334 tags334_4 + 0) = 2740140562897013778641477154668544000 := by
  rw [add_zero]
  exact ((treeFastOK50 host334 tags334_4).trans (halfFastOK50 host334 tags334_4).symm).trans halfNumber334_50

theorem number334_Grams8 : (treeFast51 host334 tags334_4 + 0) = 23177795235543313257298768253337600 := by
  rw [add_zero]
  exact ((treeFastOK51 host334 tags334_4).trans (boostFastOK51 host334 tags334_4).symm).trans halfNumber334_51

theorem number334_Grams9 : (symFast53 host334 tags334_3 + 0) = -75409820077355066014977456930816000 := by
  rw [add_zero]
  exact ((symFastOK53 host334 tags334_3).trans (quadFastOK53 host334 computedSymm334 tags334_3 tagOK334_3).symm).trans halfNumber334_53

theorem number334_Grams10 : (symFast54 host334 tags334_3 + 0) = -201995445312728511089050963869696000 := by
  rw [add_zero]
  exact ((symFastOK54 host334 tags334_3).trans (quadFastOK54 host334 computedSymm334 tags334_3 tagOK334_3).symm).trans halfNumber334_54

end Erdos23Certificate90H8Core
