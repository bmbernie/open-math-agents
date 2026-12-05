import Erdos23Certificate90H8CoreHost162GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm162 : Symmetric host162 := by
  have eq : host162 = Erdos23Enumeration.matrix 8 12786451 := Erdos23Certificate90H8.padded_eq 12786451 padding162 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number162_Grams0 : (treeFast38 host162 tags162_4 + 0) = -171024804333710612265247528873328640 := by
  rw [add_zero]
  exact ((treeFastOK38 host162 tags162_4).trans (boostFastOK38 host162 tags162_4).symm).trans halfNumber162_38

theorem number162_Grams1 : (treeFast41 host162 tags162_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host162 tags162_4).trans (boostFastOK41 host162 tags162_4).symm).trans halfNumber162_41

theorem number162_Grams2 : (symFast44 host162 tags162_2 + 0) = 12954553896948920618784875937792000 := by
  rw [add_zero]
  exact ((symFastOK44 host162 tags162_2).trans (quadFastOK44 host162 computedSymm162 tags162_2 tagOK162_2).symm).trans halfNumber162_44

theorem number162_Grams3 : (treeFast46 host162 tags162_4 + 0) = 977996259359890167607128589108838400 := by
  rw [add_zero]
  exact ((treeFastOK46 host162 tags162_4).trans (halfFastOK46 host162 tags162_4).symm).trans halfNumber162_46

theorem number162_Grams4 : (treeFast47 host162 tags162_4 + 0) = 311553932965542319602895120159211520 := by
  rw [add_zero]
  exact ((treeFastOK47 host162 tags162_4).trans (boostFastOK47 host162 tags162_4).symm).trans halfNumber162_47

theorem number162_Grams5 : (symFast48 host162 tags162_3 + 0) = -1205734918939496443082094307867238400 := by
  rw [add_zero]
  exact ((symFastOK48 host162 tags162_3).trans (quadFastOK48 host162 computedSymm162 tags162_3 tagOK162_3).symm).trans halfNumber162_48

theorem number162_Grams6 : (treeFast49 host162 tags162_4 + 0) = -1677026358890251496235721906304901120 := by
  rw [add_zero]
  exact ((treeFastOK49 host162 tags162_4).trans (boostFastOK49 host162 tags162_4).symm).trans halfNumber162_49

theorem number162_Grams7 : (treeFast50 host162 tags162_4 + 0) = -1123861996631411084765489236074086400 := by
  rw [add_zero]
  exact ((treeFastOK50 host162 tags162_4).trans (halfFastOK50 host162 tags162_4).symm).trans halfNumber162_50

theorem number162_Grams8 : (treeFast51 host162 tags162_4 + 0) = -942063895973358197966263400679813120 := by
  rw [add_zero]
  exact ((treeFastOK51 host162 tags162_4).trans (boostFastOK51 host162 tags162_4).symm).trans halfNumber162_51

theorem number162_Grams9 : (symFast53 host162 tags162_3 + 0) = 33981107690106765749929381222809600 := by
  rw [add_zero]
  exact ((symFastOK53 host162 tags162_3).trans (quadFastOK53 host162 computedSymm162 tags162_3 tagOK162_3).symm).trans halfNumber162_53

theorem number162_Grams10 : (symFast54 host162 tags162_3 + 0) = -667456677447137240723260779272601600 := by
  rw [add_zero]
  exact ((symFastOK54 host162 tags162_3).trans (quadFastOK54 host162 computedSymm162 tags162_3 tagOK162_3).symm).trans halfNumber162_54

end Erdos23Certificate90H8Core
