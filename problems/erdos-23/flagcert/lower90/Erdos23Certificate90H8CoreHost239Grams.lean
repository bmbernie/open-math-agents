import Erdos23Certificate90H8CoreHost239GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm239 : Symmetric host239 := by
  have eq : host239 = Erdos23Enumeration.matrix 8 133235 := Erdos23Certificate90H8.padded_eq 133235 padding239 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number239_Grams0 : (treeFast38 host239 tags239_4 + 0) = -178013611521302448133995579154944000 := by
  rw [add_zero]
  exact ((treeFastOK38 host239 tags239_4).trans (boostFastOK38 host239 tags239_4).symm).trans halfNumber239_38

theorem number239_Grams1 : (treeFast41 host239 tags239_4 + 0) = 118618225349388065128739182587402240 := by
  rw [add_zero]
  exact ((treeFastOK41 host239 tags239_4).trans (boostFastOK41 host239 tags239_4).symm).trans halfNumber239_41

theorem number239_Grams2 : (symFast44 host239 tags239_2 + 0) = 99744142664032781899132242881740800 := by
  rw [add_zero]
  exact ((symFastOK44 host239 tags239_2).trans (quadFastOK44 host239 computedSymm239 tags239_2 tagOK239_2).symm).trans halfNumber239_44

theorem number239_Grams3 : (treeFast46 host239 tags239_4 + 0) = -502458451384078947183012494538301440 := by
  rw [add_zero]
  exact ((treeFastOK46 host239 tags239_4).trans (halfFastOK46 host239 tags239_4).symm).trans halfNumber239_46

theorem number239_Grams4 : (treeFast47 host239 tags239_4 + 0) = -305421233808761061535300608658329600 := by
  rw [add_zero]
  exact ((treeFastOK47 host239 tags239_4).trans (boostFastOK47 host239 tags239_4).symm).trans halfNumber239_47

theorem number239_Grams5 : (symFast48 host239 tags239_3 + 0) = 243335880173993867380657407254630400 := by
  rw [add_zero]
  exact ((symFastOK48 host239 tags239_3).trans (quadFastOK48 host239 computedSymm239 tags239_3 tagOK239_3).symm).trans halfNumber239_48

theorem number239_Grams6 : (treeFast49 host239 tags239_4 + 0) = -748424690829118856774000082587074560 := by
  rw [add_zero]
  exact ((treeFastOK49 host239 tags239_4).trans (boostFastOK49 host239 tags239_4).symm).trans halfNumber239_49

theorem number239_Grams7 : (treeFast50 host239 tags239_4 + 0) = -344778665938788994460318065307443200 := by
  rw [add_zero]
  exact ((treeFastOK50 host239 tags239_4).trans (halfFastOK50 host239 tags239_4).symm).trans halfNumber239_50

theorem number239_Grams8 : (treeFast51 host239 tags239_4 + 0) = 13815712151301951105360317931601920 := by
  rw [add_zero]
  exact ((treeFastOK51 host239 tags239_4).trans (boostFastOK51 host239 tags239_4).symm).trans halfNumber239_51

theorem number239_Grams9 : (symFast53 host239 tags239_3 + 0) = 117638295200434153798172638946150400 := by
  rw [add_zero]
  exact ((symFastOK53 host239 tags239_3).trans (quadFastOK53 host239 computedSymm239 tags239_3 tagOK239_3).symm).trans halfNumber239_53

theorem number239_Grams10 : (symFast54 host239 tags239_3 + 0) = 236512942110433020398650858222387200 := by
  rw [add_zero]
  exact ((symFastOK54 host239 tags239_3).trans (quadFastOK54 host239 computedSymm239 tags239_3 tagOK239_3).symm).trans halfNumber239_54

end Erdos23Certificate90H8Core
