import Erdos23Certificate90H8CoreHost344GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm344 : Symmetric host344 := by
  have eq : host344 = Erdos23Enumeration.matrix 8 19175859 := Erdos23Certificate90H8.padded_eq 19175859 padding344 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number344_Grams0 : (treeFast38 host344 tags344_4 + 0) = 709807404332757348199911302102384640 := by
  rw [add_zero]
  exact ((treeFastOK38 host344 tags344_4).trans (boostFastOK38 host344 tags344_4).symm).trans halfNumber344_38

theorem number344_Grams1 : (treeFast41 host344 tags344_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host344 tags344_4).trans (boostFastOK41 host344 tags344_4).symm).trans halfNumber344_41

theorem number344_Grams2 : (symFast44 host344 tags344_2 + 0) = -224602551198596101292731820880691200 := by
  rw [add_zero]
  exact ((symFastOK44 host344 tags344_2).trans (quadFastOK44 host344 computedSymm344 tags344_2 tagOK344_2).symm).trans halfNumber344_44

theorem number344_Grams3 : (treeFast46 host344 tags344_4 + 0) = -1346007706418087553435195275277926400 := by
  rw [add_zero]
  exact ((treeFastOK46 host344 tags344_4).trans (halfFastOK46 host344 tags344_4).symm).trans halfNumber344_46

theorem number344_Grams4 : (treeFast47 host344 tags344_4 + 0) = 1603833380869520697772709023205621760 := by
  rw [add_zero]
  exact ((treeFastOK47 host344 tags344_4).trans (boostFastOK47 host344 tags344_4).symm).trans halfNumber344_47

theorem number344_Grams5 : (symFast48 host344 tags344_3 + 0) = -616392235191064370455919707243315200 := by
  rw [add_zero]
  exact ((symFastOK48 host344 tags344_3).trans (quadFastOK48 host344 computedSymm344 tags344_3 tagOK344_3).symm).trans halfNumber344_48

theorem number344_Grams6 : (treeFast49 host344 tags344_4 + 0) = -1819798509358982989011262561121894400 := by
  rw [add_zero]
  exact ((treeFastOK49 host344 tags344_4).trans (boostFastOK49 host344 tags344_4).symm).trans halfNumber344_49

theorem number344_Grams7 : (treeFast50 host344 tags344_4 + 0) = -3606635598083598398317055794947686400 := by
  rw [add_zero]
  exact ((treeFastOK50 host344 tags344_4).trans (halfFastOK50 host344 tags344_4).symm).trans halfNumber344_50

theorem number344_Grams8 : (treeFast51 host344 tags344_4 + 0) = 65400788491183042874187390097121280 := by
  rw [add_zero]
  exact ((treeFastOK51 host344 tags344_4).trans (boostFastOK51 host344 tags344_4).symm).trans halfNumber344_51

theorem number344_Grams9 : (symFast53 host344 tags344_3 + 0) = 215381250821846435855751401814835200 := by
  rw [add_zero]
  exact ((symFastOK53 host344 tags344_3).trans (quadFastOK53 host344 computedSymm344 tags344_3 tagOK344_3).symm).trans halfNumber344_53

theorem number344_Grams10 : (symFast54 host344 tags344_3 + 0) = -890685909367332560472097616560128000 := by
  rw [add_zero]
  exact ((symFastOK54 host344 tags344_3).trans (quadFastOK54 host344 computedSymm344 tags344_3 tagOK344_3).symm).trans halfNumber344_54

end Erdos23Certificate90H8Core
