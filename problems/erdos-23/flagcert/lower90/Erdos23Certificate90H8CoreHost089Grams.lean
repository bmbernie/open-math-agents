import Erdos23Certificate90H8CoreHost089GramsMemoPureB51
import Erdos23Certificate90H8CoreHalf38Proof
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

private theorem computedSymm89 : Symmetric host89 := by
  have eq : host89 = Erdos23Enumeration.matrix 8 134275347 := Erdos23Certificate90H8.padded_eq 134275347 padding89 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number89_Grams0 : (treeFast38 host89 tags89_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host89 tags89_4).trans (halfFastOK38 host89 tags89_4).symm).trans halfNumber89_38

theorem number89_Grams1 : (treeFast41 host89 tags89_4 + 0) = 109959500742620143361409219365867520 := by
  rw [add_zero]
  exact ((treeFastOK41 host89 tags89_4).trans (halfFastOK41 host89 tags89_4).symm).trans halfNumber89_41

theorem number89_Grams2 : (symFast44 host89 tags89_2 + 0) = -98562756416111022379547645838950400 := by
  rw [add_zero]
  exact ((symFastOK44 host89 tags89_2).trans (quadFastOK44 host89 computedSymm89 tags89_2 tagOK89_2).symm).trans halfNumber89_44

theorem number89_Grams3 : (treeFast46 host89 tags89_4 + 0) = 762649285786804686129683525777940480 := by
  rw [add_zero]
  exact ((treeFastOK46 host89 tags89_4).trans (halfFastOK46 host89 tags89_4).symm).trans halfNumber89_46

theorem number89_Grams4 : (treeFast47 host89 tags89_4 + 0) = 70892417206678093991878081673809920 := by
  rw [add_zero]
  exact ((treeFastOK47 host89 tags89_4).trans (halfFastOK47 host89 tags89_4).symm).trans halfNumber89_47

theorem number89_Grams5 : (symFast48 host89 tags89_3 + 0) = -26964385357633348612136416530278400 := by
  rw [add_zero]
  exact ((symFastOK48 host89 tags89_3).trans (quadFastOK48 host89 computedSymm89 tags89_3 tagOK89_3).symm).trans halfNumber89_48

theorem number89_Grams6 : (treeFast49 host89 tags89_4 + 0) = 133422839848508471170303529637089280 := by
  rw [add_zero]
  exact ((treeFastOK49 host89 tags89_4).trans (halfFastOK49 host89 tags89_4).symm).trans halfNumber89_49

theorem number89_Grams7 : (treeFast50 host89 tags89_4 + 0) = -978979848230787600436023785953075200 := by
  rw [add_zero]
  exact ((treeFastOK50 host89 tags89_4).trans (halfFastOK50 host89 tags89_4).symm).trans halfNumber89_50

theorem number89_Grams8 : (treeFast51 host89 tags89_4 + 0) = -41724850279305047064485082811745280 := by
  rw [add_zero]
  exact ((treeFastOK51 host89 tags89_4).trans (boostFastOK51 host89 tags89_4).symm).trans halfNumber89_51

theorem number89_Grams9 : (symFast53 host89 tags89_3 + 0) = 51831306347338510748416244441088000 := by
  rw [add_zero]
  exact ((symFastOK53 host89 tags89_3).trans (quadFastOK53 host89 computedSymm89 tags89_3 tagOK89_3).symm).trans halfNumber89_53

theorem number89_Grams10 : (symFast54 host89 tags89_3 + 0) = 8845333820414096543680390830489600 := by
  rw [add_zero]
  exact ((symFastOK54 host89 tags89_3).trans (quadFastOK54 host89 computedSymm89 tags89_3 tagOK89_3).symm).trans halfNumber89_54

end Erdos23Certificate90H8Core
