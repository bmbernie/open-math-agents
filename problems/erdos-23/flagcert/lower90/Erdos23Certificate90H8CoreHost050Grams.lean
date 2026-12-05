import Erdos23Certificate90H8CoreHost050GramsHalfPure
import Erdos23Certificate90H8CoreHalf38Proof
import Erdos23Certificate90H8CoreHalf41Proof
import Erdos23Certificate90H8CoreHalf44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreHalf47Proof
import Erdos23Certificate90H8CoreHalf48Proof
import Erdos23Certificate90H8CoreHalf49Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreHalf51Proof
import Erdos23Certificate90H8CoreHalf53Proof
import Erdos23Certificate90H8CoreHalf54Proof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem number50_Grams0 : (treeFast38 host50 tags50_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host50 tags50_4).trans (halfFastOK38 host50 tags50_4).symm).trans halfNumber50_38

theorem number50_Grams1 : (treeFast41 host50 tags50_4 + 0) = 1792274137142513555902880272405340160 := by
  rw [add_zero]
  exact ((treeFastOK41 host50 tags50_4).trans (halfFastOK41 host50 tags50_4).symm).trans halfNumber50_41

theorem number50_Grams2 : (symFast44 host50 tags50_2 + 0) = 57632649916953215524595490511257600 := by
  rw [add_zero]
  exact ((symFastOK44 host50 tags50_2).trans (halfFastOK44 host50 tags50_2).symm).trans halfNumber50_44

theorem number50_Grams3 : (treeFast46 host50 tags50_4 + 0) = 257167325594616815526154718874624000 := by
  rw [add_zero]
  exact ((treeFastOK46 host50 tags50_4).trans (halfFastOK46 host50 tags50_4).symm).trans halfNumber50_46

theorem number50_Grams4 : (treeFast47 host50 tags50_4 + 0) = -12235676127800764527240378169651200 := by
  rw [add_zero]
  exact ((treeFastOK47 host50 tags50_4).trans (halfFastOK47 host50 tags50_4).symm).trans halfNumber50_47

theorem number50_Grams5 : (symFast48 host50 tags50_3 + 0) = -9732568189655095450574735773900800 := by
  rw [add_zero]
  exact ((symFastOK48 host50 tags50_3).trans (halfFastOK48 host50 tags50_3).symm).trans halfNumber50_48

theorem number50_Grams6 : (treeFast49 host50 tags50_4 + 0) = -978375162878585399947378987369082880 := by
  rw [add_zero]
  exact ((treeFastOK49 host50 tags50_4).trans (halfFastOK49 host50 tags50_4).symm).trans halfNumber50_49

theorem number50_Grams7 : (treeFast50 host50 tags50_4 + 0) = 1289555702527639602536017541053378560 := by
  rw [add_zero]
  exact ((treeFastOK50 host50 tags50_4).trans (halfFastOK50 host50 tags50_4).symm).trans halfNumber50_50

theorem number50_Grams8 : (treeFast51 host50 tags50_4 + 0) = 136265793410644890383849421574195200 := by
  rw [add_zero]
  exact ((treeFastOK51 host50 tags50_4).trans (halfFastOK51 host50 tags50_4).symm).trans halfNumber50_51

theorem number50_Grams9 : (symFast53 host50 tags50_3 + 0) = -121105130445423664741026888023808000 := by
  rw [add_zero]
  exact ((symFastOK53 host50 tags50_3).trans (halfFastOK53 host50 tags50_3).symm).trans halfNumber50_53

theorem number50_Grams10 : (symFast54 host50 tags50_3 + 0) = -395523360993500957043899414957260800 := by
  rw [add_zero]
  exact ((symFastOK54 host50 tags50_3).trans (halfFastOK54 host50 tags50_3).symm).trans halfNumber50_54

end Erdos23Certificate90H8Core
