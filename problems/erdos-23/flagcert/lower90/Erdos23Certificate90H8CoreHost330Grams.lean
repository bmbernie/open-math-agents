import Erdos23Certificate90H8CoreHost330GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm330 : Symmetric host330 := by
  have eq : host330 = Erdos23Enumeration.matrix 8 16816563 := Erdos23Certificate90H8.padded_eq 16816563 padding330 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number330_Grams0 : (treeFast38 host330 tags330_4 + 0) = 991709264051266633761588806000885760 := by
  rw [add_zero]
  exact ((treeFastOK38 host330 tags330_4).trans (boostFastOK38 host330 tags330_4).symm).trans halfNumber330_38

theorem number330_Grams1 : (treeFast41 host330 tags330_4 + 0) = 253576798585982701030656752639569920 := by
  rw [add_zero]
  exact ((treeFastOK41 host330 tags330_4).trans (boostFastOK41 host330 tags330_4).symm).trans halfNumber330_41

theorem number330_Grams2 : (symFast44 host330 tags330_2 + 0) = 56554287163880199493329220858675200 := by
  rw [add_zero]
  exact ((symFastOK44 host330 tags330_2).trans (quadFastOK44 host330 computedSymm330 tags330_2 tagOK330_2).symm).trans halfNumber330_44

theorem number330_Grams3 : (treeFast46 host330 tags330_4 + 0) = -1430186603029484385701916193940766720 := by
  rw [add_zero]
  exact ((treeFastOK46 host330 tags330_4).trans (halfFastOK46 host330 tags330_4).symm).trans halfNumber330_46

theorem number330_Grams4 : (treeFast47 host330 tags330_4 + 0) = -203014715236739048205932897734778880 := by
  rw [add_zero]
  exact ((treeFastOK47 host330 tags330_4).trans (boostFastOK47 host330 tags330_4).symm).trans halfNumber330_47

theorem number330_Grams5 : (symFast48 host330 tags330_3 + 0) = 81416496325429597089737200370688000 := by
  rw [add_zero]
  exact ((symFastOK48 host330 tags330_3).trans (quadFastOK48 host330 computedSymm330 tags330_3 tagOK330_3).symm).trans halfNumber330_48

theorem number330_Grams6 : (treeFast49 host330 tags330_4 + 0) = 138041532493804043439610877578690560 := by
  rw [add_zero]
  exact ((treeFastOK49 host330 tags330_4).trans (boostFastOK49 host330 tags330_4).symm).trans halfNumber330_49

theorem number330_Grams7 : (treeFast50 host330 tags330_4 + 0) = 298624834791151585088460862396170240 := by
  rw [add_zero]
  exact ((treeFastOK50 host330 tags330_4).trans (halfFastOK50 host330 tags330_4).symm).trans halfNumber330_50

theorem number330_Grams8 : (treeFast51 host330 tags330_4 + 0) = 236907466788468804197998676578652160 := by
  rw [add_zero]
  exact ((treeFastOK51 host330 tags330_4).trans (boostFastOK51 host330 tags330_4).symm).trans halfNumber330_51

theorem number330_Grams9 : (symFast53 host330 tags330_3 + 0) = 37994755661094029181303828780748800 := by
  rw [add_zero]
  exact ((symFastOK53 host330 tags330_3).trans (quadFastOK53 host330 computedSymm330 tags330_3 tagOK330_3).symm).trans halfNumber330_53

theorem number330_Grams10 : (symFast54 host330 tags330_3 + 0) = -564240746370716880158256348325478400 := by
  rw [add_zero]
  exact ((symFastOK54 host330 tags330_3).trans (quadFastOK54 host330 computedSymm330 tags330_3 tagOK330_3).symm).trans halfNumber330_54

end Erdos23Certificate90H8Core
