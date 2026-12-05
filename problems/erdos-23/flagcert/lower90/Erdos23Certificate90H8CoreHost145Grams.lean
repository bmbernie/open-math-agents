import Erdos23Certificate90H8CoreHost145GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm145 : Symmetric host145 := by
  have eq : host145 = Erdos23Enumeration.matrix 8 39699 := Erdos23Certificate90H8.padded_eq 39699 padding145 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number145_Grams0 : (treeFast38 host145 tags145_4 + 0) = -44312186167109855963611180408442880 := by
  rw [add_zero]
  exact ((treeFastOK38 host145 tags145_4).trans (boostFastOK38 host145 tags145_4).symm).trans halfNumber145_38

theorem number145_Grams1 : (treeFast41 host145 tags145_4 + 0) = 41880003371161576477735588699207680 := by
  rw [add_zero]
  exact ((treeFastOK41 host145 tags145_4).trans (boostFastOK41 host145 tags145_4).symm).trans halfNumber145_41

theorem number145_Grams2 : (symFast44 host145 tags145_2 + 0) = 13310894472691621403197814435020800 := by
  rw [add_zero]
  exact ((symFastOK44 host145 tags145_2).trans (quadFastOK44 host145 computedSymm145 tags145_2 tagOK145_2).symm).trans halfNumber145_44

theorem number145_Grams3 : (treeFast46 host145 tags145_4 + 0) = -133094052270318893217691912652943360 := by
  rw [add_zero]
  exact ((treeFastOK46 host145 tags145_4).trans (halfFastOK46 host145 tags145_4).symm).trans halfNumber145_46

theorem number145_Grams4 : (treeFast47 host145 tags145_4 + 0) = -52347010495524519422593172508610560 := by
  rw [add_zero]
  exact ((treeFastOK47 host145 tags145_4).trans (boostFastOK47 host145 tags145_4).symm).trans halfNumber145_47

theorem number145_Grams5 : (symFast48 host145 tags145_3 + 0) = 12884890338878132670175952776396800 := by
  rw [add_zero]
  exact ((symFastOK48 host145 tags145_3).trans (quadFastOK48 host145 computedSymm145 tags145_3 tagOK145_3).symm).trans halfNumber145_48

theorem number145_Grams6 : (treeFast49 host145 tags145_4 + 0) = -42226468223329033856372664264499200 := by
  rw [add_zero]
  exact ((treeFastOK49 host145 tags145_4).trans (boostFastOK49 host145 tags145_4).symm).trans halfNumber145_49

theorem number145_Grams7 : (treeFast50 host145 tags145_4 + 0) = 481899770660382859116153331132170240 := by
  rw [add_zero]
  exact ((treeFastOK50 host145 tags145_4).trans (halfFastOK50 host145 tags145_4).symm).trans halfNumber145_50

theorem number145_Grams8 : (treeFast51 host145 tags145_4 + 0) = -70783461554018547910411305580830720 := by
  rw [add_zero]
  exact ((treeFastOK51 host145 tags145_4).trans (boostFastOK51 host145 tags145_4).symm).trans halfNumber145_51

theorem number145_Grams9 : (symFast53 host145 tags145_3 + 0) = 47920008020119178969751708478003200 := by
  rw [add_zero]
  exact ((symFastOK53 host145 tags145_3).trans (quadFastOK53 host145 computedSymm145 tags145_3 tagOK145_3).symm).trans halfNumber145_53

theorem number145_Grams10 : (symFast54 host145 tags145_3 + 0) = 129219835195804564484324203157913600 := by
  rw [add_zero]
  exact ((symFastOK54 host145 tags145_3).trans (quadFastOK54 host145 computedSymm145 tags145_3 tagOK145_3).symm).trans halfNumber145_54

end Erdos23Certificate90H8Core
