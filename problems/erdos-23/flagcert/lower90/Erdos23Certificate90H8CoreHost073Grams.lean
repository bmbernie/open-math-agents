import Erdos23Certificate90H8CoreHost073GramsMixedPure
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

private theorem computedSymm73 : Symmetric host73 := by
  have eq : host73 = Erdos23Enumeration.matrix 8 8467 := Erdos23Certificate90H8.padded_eq 8467 padding73 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number73_Grams0 : (treeFast38 host73 tags73_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host73 tags73_4).trans (halfFastOK38 host73 tags73_4).symm).trans halfNumber73_38

theorem number73_Grams1 : (treeFast41 host73 tags73_4 + 0) = -189843744313595322878395267425669120 := by
  rw [add_zero]
  exact ((treeFastOK41 host73 tags73_4).trans (halfFastOK41 host73 tags73_4).symm).trans halfNumber73_41

theorem number73_Grams2 : (symFast44 host73 tags73_2 + 0) = -60142739959913655011086753372569600 := by
  rw [add_zero]
  exact ((symFastOK44 host73 tags73_2).trans (quadFastOK44 host73 computedSymm73 tags73_2 tagOK73_2).symm).trans halfNumber73_44

theorem number73_Grams3 : (treeFast46 host73 tags73_4 + 0) = -2425844160354554051342385025661091840 := by
  rw [add_zero]
  exact ((treeFastOK46 host73 tags73_4).trans (halfFastOK46 host73 tags73_4).symm).trans halfNumber73_46

theorem number73_Grams4 : (treeFast47 host73 tags73_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK47 host73 tags73_4).trans (halfFastOK47 host73 tags73_4).symm).trans halfNumber73_47

theorem number73_Grams5 : (symFast48 host73 tags73_3 + 0) = -73166785219214853812377220824473600 := by
  rw [add_zero]
  exact ((symFastOK48 host73 tags73_3).trans (quadFastOK48 host73 computedSymm73 tags73_3 tagOK73_3).symm).trans halfNumber73_48

theorem number73_Grams6 : (treeFast49 host73 tags73_4 + 0) = -1001504433398889363521721526945013760 := by
  rw [add_zero]
  exact ((treeFastOK49 host73 tags73_4).trans (halfFastOK49 host73 tags73_4).symm).trans halfNumber73_49

theorem number73_Grams7 : (treeFast50 host73 tags73_4 + 0) = -175418595300964187852998300980264960 := by
  rw [add_zero]
  exact ((treeFastOK50 host73 tags73_4).trans (halfFastOK50 host73 tags73_4).symm).trans halfNumber73_50

theorem number73_Grams8 : (treeFast51 host73 tags73_4 + 0) = 145497890113778647943035801746954240 := by
  rw [add_zero]
  exact ((treeFastOK51 host73 tags73_4).trans (halfFastOK51 host73 tags73_4).symm).trans halfNumber73_51

theorem number73_Grams9 : (symFast53 host73 tags73_3 + 0) = 149655101691177571342434165127065600 := by
  rw [add_zero]
  exact ((symFastOK53 host73 tags73_3).trans (quadFastOK53 host73 computedSymm73 tags73_3 tagOK73_3).symm).trans halfNumber73_53

theorem number73_Grams10 : (symFast54 host73 tags73_3 + 0) = -4963733784141274448895898268467200 := by
  rw [add_zero]
  exact ((symFastOK54 host73 tags73_3).trans (quadFastOK54 host73 computedSymm73 tags73_3 tagOK73_3).symm).trans halfNumber73_54

end Erdos23Certificate90H8Core
