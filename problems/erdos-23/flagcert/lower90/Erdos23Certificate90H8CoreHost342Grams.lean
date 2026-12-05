import Erdos23Certificate90H8CoreHost342GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm342 : Symmetric host342 := by
  have eq : host342 = Erdos23Enumeration.matrix 8 2398643 := Erdos23Certificate90H8.padded_eq 2398643 padding342 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number342_Grams0 : (treeFast38 host342 tags342_4 + 0) = 1248161676783372937070729737478092800 := by
  rw [add_zero]
  exact ((treeFastOK38 host342 tags342_4).trans (boostFastOK38 host342 tags342_4).symm).trans halfNumber342_38

theorem number342_Grams1 : (treeFast41 host342 tags342_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host342 tags342_4).trans (boostFastOK41 host342 tags342_4).symm).trans halfNumber342_41

theorem number342_Grams2 : (symFast44 host342 tags342_2 + 0) = -106703076246946916377067714823782400 := by
  rw [add_zero]
  exact ((symFastOK44 host342 tags342_2).trans (quadFastOK44 host342 computedSymm342 tags342_2 tagOK342_2).symm).trans halfNumber342_44

theorem number342_Grams3 : (treeFast46 host342 tags342_4 + 0) = -683969003281264723659875029788057600 := by
  rw [add_zero]
  exact ((treeFastOK46 host342 tags342_4).trans (halfFastOK46 host342 tags342_4).symm).trans halfNumber342_46

theorem number342_Grams4 : (treeFast47 host342 tags342_4 + 0) = 403968897849566806765237223564021760 := by
  rw [add_zero]
  exact ((treeFastOK47 host342 tags342_4).trans (boostFastOK47 host342 tags342_4).symm).trans halfNumber342_47

theorem number342_Grams5 : (symFast48 host342 tags342_3 + 0) = -297419940417499401391457618856960000 := by
  rw [add_zero]
  exact ((symFastOK48 host342 tags342_3).trans (quadFastOK48 host342 computedSymm342 tags342_3 tagOK342_3).symm).trans halfNumber342_48

theorem number342_Grams6 : (treeFast49 host342 tags342_4 + 0) = 90029387898342581067064491318374400 := by
  rw [add_zero]
  exact ((treeFastOK49 host342 tags342_4).trans (boostFastOK49 host342 tags342_4).symm).trans halfNumber342_49

theorem number342_Grams7 : (treeFast50 host342 tags342_4 + 0) = -503370089470202336243796018109132800 := by
  rw [add_zero]
  exact ((treeFastOK50 host342 tags342_4).trans (halfFastOK50 host342 tags342_4).symm).trans halfNumber342_50

theorem number342_Grams8 : (treeFast51 host342 tags342_4 + 0) = 84464998832375045039843531357015040 := by
  rw [add_zero]
  exact ((treeFastOK51 host342 tags342_4).trans (boostFastOK51 host342 tags342_4).symm).trans halfNumber342_51

theorem number342_Grams9 : (symFast53 host342 tags342_3 + 0) = 9786453121803274427982212466278400 := by
  rw [add_zero]
  exact ((symFastOK53 host342 tags342_3).trans (quadFastOK53 host342 computedSymm342 tags342_3 tagOK342_3).symm).trans halfNumber342_53

theorem number342_Grams10 : (symFast54 host342 tags342_3 + 0) = -626937510708409325791707886583808000 := by
  rw [add_zero]
  exact ((symFastOK54 host342 tags342_3).trans (quadFastOK54 host342 computedSymm342 tags342_3 tagOK342_3).symm).trans halfNumber342_54

end Erdos23Certificate90H8Core
