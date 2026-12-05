import Erdos23Certificate90H8CoreHost169GramsMemoPureB38B51
import Erdos23Certificate90H8CoreBoost38Proof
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

private theorem computedSymm169 : Symmetric host169 := by
  have eq : host169 = Erdos23Enumeration.matrix 8 33823507 := Erdos23Certificate90H8.padded_eq 33823507 padding169 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number169_Grams0 : (treeFast38 host169 tags169_4 + 0) = -306816635393017341525251074984550400 := by
  rw [add_zero]
  exact ((treeFastOK38 host169 tags169_4).trans (boostFastOK38 host169 tags169_4).symm).trans halfNumber169_38

theorem number169_Grams1 : (treeFast41 host169 tags169_4 + 0) = -308849114814927696936022385225502720 := by
  rw [add_zero]
  exact ((treeFastOK41 host169 tags169_4).trans (halfFastOK41 host169 tags169_4).symm).trans halfNumber169_41

theorem number169_Grams2 : (symFast44 host169 tags169_2 + 0) = 78649796613893381150535173387059200 := by
  rw [add_zero]
  exact ((symFastOK44 host169 tags169_2).trans (quadFastOK44 host169 computedSymm169 tags169_2 tagOK169_2).symm).trans halfNumber169_44

theorem number169_Grams3 : (treeFast46 host169 tags169_4 + 0) = 315801662460094549426650226578800640 := by
  rw [add_zero]
  exact ((treeFastOK46 host169 tags169_4).trans (halfFastOK46 host169 tags169_4).symm).trans halfNumber169_46

theorem number169_Grams4 : (treeFast47 host169 tags169_4 + 0) = -152654813817890323913598053026160640 := by
  rw [add_zero]
  exact ((treeFastOK47 host169 tags169_4).trans (halfFastOK47 host169 tags169_4).symm).trans halfNumber169_47

theorem number169_Grams5 : (symFast48 host169 tags169_3 + 0) = -3779146144658559452307060671078400 := by
  rw [add_zero]
  exact ((symFastOK48 host169 tags169_3).trans (quadFastOK48 host169 computedSymm169 tags169_3 tagOK169_3).symm).trans halfNumber169_48

theorem number169_Grams6 : (treeFast49 host169 tags169_4 + 0) = -371805387097962225513390403274956800 := by
  rw [add_zero]
  exact ((treeFastOK49 host169 tags169_4).trans (halfFastOK49 host169 tags169_4).symm).trans halfNumber169_49

theorem number169_Grams7 : (treeFast50 host169 tags169_4 + 0) = -214165375897322940100334653126533120 := by
  rw [add_zero]
  exact ((treeFastOK50 host169 tags169_4).trans (halfFastOK50 host169 tags169_4).symm).trans halfNumber169_50

theorem number169_Grams8 : (treeFast51 host169 tags169_4 + 0) = -41658192054124880002754195786526720 := by
  rw [add_zero]
  exact ((treeFastOK51 host169 tags169_4).trans (boostFastOK51 host169 tags169_4).symm).trans halfNumber169_51

theorem number169_Grams9 : (symFast53 host169 tags169_3 + 0) = 128689207191152371169577196803993600 := by
  rw [add_zero]
  exact ((symFastOK53 host169 tags169_3).trans (quadFastOK53 host169 computedSymm169 tags169_3 tagOK169_3).symm).trans halfNumber169_53

theorem number169_Grams10 : (symFast54 host169 tags169_3 + 0) = 159049949040866778655304848195584000 := by
  rw [add_zero]
  exact ((symFastOK54 host169 tags169_3).trans (quadFastOK54 host169 computedSymm169 tags169_3 tagOK169_3).symm).trans halfNumber169_54

end Erdos23Certificate90H8Core
