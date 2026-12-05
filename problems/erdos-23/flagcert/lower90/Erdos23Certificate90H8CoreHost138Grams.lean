import Erdos23Certificate90H8CoreHost138GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm138 : Symmetric host138 := by
  have eq : host138 = Erdos23Enumeration.matrix 8 34670355 := Erdos23Certificate90H8.padded_eq 34670355 padding138 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number138_Grams0 : (treeFast38 host138 tags138_4 + 0) = 18951079537702359893015521667205120 := by
  rw [add_zero]
  exact ((treeFastOK38 host138 tags138_4).trans (boostFastOK38 host138 tags138_4).symm).trans halfNumber138_38

theorem number138_Grams1 : (treeFast41 host138 tags138_4 + 0) = 630862281901586712374969559844792320 := by
  rw [add_zero]
  exact ((treeFastOK41 host138 tags138_4).trans (boostFastOK41 host138 tags138_4).symm).trans halfNumber138_41

theorem number138_Grams2 : (symFast44 host138 tags138_2 + 0) = -5885144961569742840272018900582400 := by
  rw [add_zero]
  exact ((symFastOK44 host138 tags138_2).trans (quadFastOK44 host138 computedSymm138 tags138_2 tagOK138_2).symm).trans halfNumber138_44

theorem number138_Grams3 : (treeFast46 host138 tags138_4 + 0) = 136325058866141280582119689776291840 := by
  rw [add_zero]
  exact ((treeFastOK46 host138 tags138_4).trans (halfFastOK46 host138 tags138_4).symm).trans halfNumber138_46

theorem number138_Grams4 : (treeFast47 host138 tags138_4 + 0) = -7588575366779034857371964052295680 := by
  rw [add_zero]
  exact ((treeFastOK47 host138 tags138_4).trans (boostFastOK47 host138 tags138_4).symm).trans halfNumber138_47

theorem number138_Grams5 : (symFast48 host138 tags138_3 + 0) = 7569380974695394519641569583513600 := by
  rw [add_zero]
  exact ((symFastOK48 host138 tags138_3).trans (quadFastOK48 host138 computedSymm138 tags138_3 tagOK138_3).symm).trans halfNumber138_48

theorem number138_Grams6 : (treeFast49 host138 tags138_4 + 0) = -173321302661450443386603788079697920 := by
  rw [add_zero]
  exact ((treeFastOK49 host138 tags138_4).trans (boostFastOK49 host138 tags138_4).symm).trans halfNumber138_49

theorem number138_Grams7 : (treeFast50 host138 tags138_4 + 0) = -191826146326314445636077085266247680 := by
  rw [add_zero]
  exact ((treeFastOK50 host138 tags138_4).trans (halfFastOK50 host138 tags138_4).symm).trans halfNumber138_50

theorem number138_Grams8 : (treeFast51 host138 tags138_4 + 0) = 50589151667632387468630592232944640 := by
  rw [add_zero]
  exact ((treeFastOK51 host138 tags138_4).trans (boostFastOK51 host138 tags138_4).symm).trans halfNumber138_51

theorem number138_Grams9 : (symFast53 host138 tags138_3 + 0) = 166133647219372960144044074329497600 := by
  rw [add_zero]
  exact ((symFastOK53 host138 tags138_3).trans (quadFastOK53 host138 computedSymm138 tags138_3 tagOK138_3).symm).trans halfNumber138_53

theorem number138_Grams10 : (symFast54 host138 tags138_3 + 0) = 36103051568856417858101691290419200 := by
  rw [add_zero]
  exact ((symFastOK54 host138 tags138_3).trans (quadFastOK54 host138 computedSymm138 tags138_3 tagOK138_3).symm).trans halfNumber138_54

end Erdos23Certificate90H8Core
