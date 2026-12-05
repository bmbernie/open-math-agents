import Erdos23Certificate90H8CoreHost164GramsMemoPureB38B41B47B49B510
import Erdos23Certificate90H8CoreHost164GramsMemoPureB38B41B47B49B511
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

private theorem computedSymm164 : Symmetric host164 := by
  have eq : host164 = Erdos23Enumeration.matrix 8 19077907 := Erdos23Certificate90H8.padded_eq 19077907 padding164 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number164_Grams0 : (treeFast38 host164 tags164_4 + 0) = 1194705557628103329484067960787394560 := by
  rw [add_zero]
  exact ((treeFastOK38 host164 tags164_4).trans (boostFastOK38 host164 tags164_4).symm).trans halfNumber164_38

theorem number164_Grams1 : (treeFast41 host164 tags164_4 + 0) = -531096668022923997421688632220129280 := by
  rw [add_zero]
  exact ((treeFastOK41 host164 tags164_4).trans (boostFastOK41 host164 tags164_4).symm).trans halfNumber164_41

theorem number164_Grams2 : (symFast44 host164 tags164_2 + 0) = -12412040351192499292928383043174400 := by
  rw [add_zero]
  exact ((symFastOK44 host164 tags164_2).trans (quadFastOK44 host164 computedSymm164 tags164_2 tagOK164_2).symm).trans halfNumber164_44

theorem number164_Grams3 : (treeFast46 host164 tags164_4 + 0) = -244588156955556775231392609110876160 := by
  rw [add_zero]
  exact ((treeFastOK46 host164 tags164_4).trans (halfFastOK46 host164 tags164_4).symm).trans halfNumber164_46

theorem number164_Grams4 : (treeFast47 host164 tags164_4 + 0) = -471796543115162353142762518395002880 := by
  rw [add_zero]
  exact ((treeFastOK47 host164 tags164_4).trans (boostFastOK47 host164 tags164_4).symm).trans halfNumber164_47

theorem number164_Grams5 : (symFast48 host164 tags164_3 + 0) = -242893264817793032197873775377459200 := by
  rw [add_zero]
  exact ((symFastOK48 host164 tags164_3).trans (quadFastOK48 host164 computedSymm164 tags164_3 tagOK164_3).symm).trans halfNumber164_48

theorem number164_Grams6 : (treeFast49 host164 tags164_4 + 0) = 836286531136980836739165935352852480 := by
  rw [add_zero]
  exact ((treeFastOK49 host164 tags164_4).trans (boostFastOK49 host164 tags164_4).symm).trans halfNumber164_49

theorem number164_Grams7 : (treeFast50 host164 tags164_4 + 0) = 714633521660141879804140476730552320 := by
  rw [add_zero]
  exact ((treeFastOK50 host164 tags164_4).trans (halfFastOK50 host164 tags164_4).symm).trans halfNumber164_50

theorem number164_Grams8 : (treeFast51 host164 tags164_4 + 0) = 107174600285515059951923731624673280 := by
  rw [add_zero]
  exact ((treeFastOK51 host164 tags164_4).trans (boostFastOK51 host164 tags164_4).symm).trans halfNumber164_51

theorem number164_Grams9 : (symFast53 host164 tags164_3 + 0) = 104397421270308063371029273735987200 := by
  rw [add_zero]
  exact ((symFastOK53 host164 tags164_3).trans (quadFastOK53 host164 computedSymm164 tags164_3 tagOK164_3).symm).trans halfNumber164_53

theorem number164_Grams10 : (symFast54 host164 tags164_3 + 0) = -132268394056250919856678841076940800 := by
  rw [add_zero]
  exact ((symFastOK54 host164 tags164_3).trans (quadFastOK54 host164 computedSymm164 tags164_3 tagOK164_3).symm).trans halfNumber164_54

end Erdos23Certificate90H8Core
