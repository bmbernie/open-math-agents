import Erdos23Certificate90H8CoreHost337GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm337 : Symmetric host337 := by
  have eq : host337 = Erdos23Enumeration.matrix 8 2300339 := Erdos23Certificate90H8.padded_eq 2300339 padding337 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number337_Grams0 : (treeFast38 host337 tags337_4 + 0) = -5798476970615094616812303890165882880 := by
  rw [add_zero]
  exact ((treeFastOK38 host337 tags337_4).trans (boostFastOK38 host337 tags337_4).symm).trans halfNumber337_38

theorem number337_Grams1 : (treeFast41 host337 tags337_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host337 tags337_4).trans (boostFastOK41 host337 tags337_4).symm).trans halfNumber337_41

theorem number337_Grams2 : (symFast44 host337 tags337_2 + 0) = 36056335970828939510826081062092800 := by
  rw [add_zero]
  exact ((symFastOK44 host337 tags337_2).trans (quadFastOK44 host337 computedSymm337 tags337_2 tagOK337_2).symm).trans halfNumber337_44

theorem number337_Grams3 : (treeFast46 host337 tags337_4 + 0) = -2894022620902958675245331470896660480 := by
  rw [add_zero]
  exact ((treeFastOK46 host337 tags337_4).trans (halfFastOK46 host337 tags337_4).symm).trans halfNumber337_46

theorem number337_Grams4 : (treeFast47 host337 tags337_4 + 0) = 2181808482119150716355461387989073920 := by
  rw [add_zero]
  exact ((treeFastOK47 host337 tags337_4).trans (boostFastOK47 host337 tags337_4).symm).trans halfNumber337_47

theorem number337_Grams5 : (symFast48 host337 tags337_3 + 0) = -25533087460087757237547879991910400 := by
  rw [add_zero]
  exact ((symFastOK48 host337 tags337_3).trans (quadFastOK48 host337 computedSymm337 tags337_3 tagOK337_3).symm).trans halfNumber337_48

theorem number337_Grams6 : (treeFast49 host337 tags337_4 + 0) = 2635679905329793512914292817671413760 := by
  rw [add_zero]
  exact ((treeFastOK49 host337 tags337_4).trans (boostFastOK49 host337 tags337_4).symm).trans halfNumber337_49

theorem number337_Grams7 : (treeFast50 host337 tags337_4 + 0) = 1256906152081990903756090287469363200 := by
  rw [add_zero]
  exact ((treeFastOK50 host337 tags337_4).trans (halfFastOK50 host337 tags337_4).symm).trans halfNumber337_50

theorem number337_Grams8 : (treeFast51 host337 tags337_4 + 0) = -916288274961442530404574750987079680 := by
  rw [add_zero]
  exact ((treeFastOK51 host337 tags337_4).trans (boostFastOK51 host337 tags337_4).symm).trans halfNumber337_51

theorem number337_Grams9 : (symFast53 host337 tags337_3 + 0) = 502991567900941863105188031744000000 := by
  rw [add_zero]
  exact ((symFastOK53 host337 tags337_3).trans (quadFastOK53 host337 computedSymm337 tags337_3 tagOK337_3).symm).trans halfNumber337_53

theorem number337_Grams10 : (symFast54 host337 tags337_3 + 0) = -611679604601828222561372902273843200 := by
  rw [add_zero]
  exact ((symFastOK54 host337 tags337_3).trans (quadFastOK54 host337 computedSymm337 tags337_3 tagOK337_3).symm).trans halfNumber337_54

end Erdos23Certificate90H8Core
