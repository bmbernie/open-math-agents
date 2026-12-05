import Erdos23Certificate90H8CoreHost357GramsMixedPure
import Erdos23Certificate90H8CoreHalf38Proof
import Erdos23Certificate90H8CoreHalf41Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreHalf47Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreHalf49Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreHalf51Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8HostPadding

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core Erdos23Enumeration

private theorem computedSymm357 : Symmetric host357 := by
  have eq : host357 = Erdos23Enumeration.matrix 8 16819635 := Erdos23Certificate90H8.padded_eq 16819635 padding357 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number357_Grams0 : (treeFast38 host357 tags357_4 + 0) = -115286618276690803434852950028257280 := by
  rw [add_zero]
  exact ((treeFastOK38 host357 tags357_4).trans (halfFastOK38 host357 tags357_4).symm).trans halfNumber357_38

theorem number357_Grams1 : (treeFast41 host357 tags357_4 + 0) = 53663981181352581120842654672486400 := by
  rw [add_zero]
  exact ((treeFastOK41 host357 tags357_4).trans (halfFastOK41 host357 tags357_4).symm).trans halfNumber357_41

theorem number357_Grams2 : (symFast44 host357 tags357_2 + 0) = 16909614656772451906485582279475200 := by
  rw [add_zero]
  exact ((symFastOK44 host357 tags357_2).trans (quadFastOK44 host357 computedSymm357 tags357_2 tagOK357_2).symm).trans halfNumber357_44

theorem number357_Grams3 : (treeFast46 host357 tags357_4 + 0) = -74631832220702173775677970594549760 := by
  rw [add_zero]
  exact ((treeFastOK46 host357 tags357_4).trans (halfFastOK46 host357 tags357_4).symm).trans halfNumber357_46

theorem number357_Grams4 : (treeFast47 host357 tags357_4 + 0) = 666622037015068481257289942785474560 := by
  rw [add_zero]
  exact ((treeFastOK47 host357 tags357_4).trans (halfFastOK47 host357 tags357_4).symm).trans halfNumber357_47

theorem number357_Grams5 : (symFast48 host357 tags357_3 + 0) = -299646786598225373312776985408409600 := by
  rw [add_zero]
  exact ((symFastOK48 host357 tags357_3).trans (quadFastOK48 host357 computedSymm357 tags357_3 tagOK357_3).symm).trans halfNumber357_48

theorem number357_Grams6 : (treeFast49 host357 tags357_4 + 0) = -1141313376391169285936775311491276800 := by
  rw [add_zero]
  exact ((treeFastOK49 host357 tags357_4).trans (halfFastOK49 host357 tags357_4).symm).trans halfNumber357_49

theorem number357_Grams7 : (treeFast50 host357 tags357_4 + 0) = 1191116992800618075733254084306862080 := by
  rw [add_zero]
  exact ((treeFastOK50 host357 tags357_4).trans (halfFastOK50 host357 tags357_4).symm).trans halfNumber357_50

theorem number357_Grams8 : (treeFast51 host357 tags357_4 + 0) = 25855240450322733060831469169141760 := by
  rw [add_zero]
  exact ((treeFastOK51 host357 tags357_4).trans (halfFastOK51 host357 tags357_4).symm).trans halfNumber357_51

theorem number357_Grams9 : (symFast53 host357 tags357_3 + 0) = 6731258597950793985045007410585600 := by
  rw [add_zero]
  exact ((symFastOK53 host357 tags357_3).trans (quadFastOK53 host357 computedSymm357 tags357_3 tagOK357_3).symm).trans halfNumber357_53

theorem number357_Grams10 : (symFast54 host357 tags357_3 + 0) = -189742952638221387095060394393600000 := by
  rw [add_zero]
  exact ((symFastOK54 host357 tags357_3).trans (quadFastOK54 host357 computedSymm357 tags357_3 tagOK357_3).symm).trans halfNumber357_54

end Erdos23Certificate90H8Core
