import Erdos23Certificate90H8CoreHost180GramsHalfPure0
import Erdos23Certificate90H8CoreHost180GramsHalfPure1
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

theorem number180_Grams0 : (treeFast38 host180 tags180_4 + 0) = 1459427354678971902280454128159672320 := by
  rw [add_zero]
  exact ((treeFastOK38 host180 tags180_4).trans (halfFastOK38 host180 tags180_4).symm).trans halfNumber180_38

theorem number180_Grams1 : (treeFast41 host180 tags180_4 + 0) = 233546416715292120345976980862740480 := by
  rw [add_zero]
  exact ((treeFastOK41 host180 tags180_4).trans (halfFastOK41 host180 tags180_4).symm).trans halfNumber180_41

theorem number180_Grams2 : (symFast44 host180 tags180_2 + 0) = 63963579429323767447750639219507200 := by
  rw [add_zero]
  exact ((symFastOK44 host180 tags180_2).trans (halfFastOK44 host180 tags180_2).symm).trans halfNumber180_44

theorem number180_Grams3 : (treeFast46 host180 tags180_4 + 0) = -188952859529808716856283660467118080 := by
  rw [add_zero]
  exact ((treeFastOK46 host180 tags180_4).trans (halfFastOK46 host180 tags180_4).symm).trans halfNumber180_46

theorem number180_Grams4 : (treeFast47 host180 tags180_4 + 0) = 366720529616023100258123121886371840 := by
  rw [add_zero]
  exact ((treeFastOK47 host180 tags180_4).trans (halfFastOK47 host180 tags180_4).symm).trans halfNumber180_47

theorem number180_Grams5 : (symFast48 host180 tags180_3 + 0) = 160892256531787002693594011750400000 := by
  rw [add_zero]
  exact ((symFastOK48 host180 tags180_3).trans (halfFastOK48 host180 tags180_3).symm).trans halfNumber180_48

theorem number180_Grams6 : (treeFast49 host180 tags180_4 + 0) = -219257753805355967287683572021944320 := by
  rw [add_zero]
  exact ((treeFastOK49 host180 tags180_4).trans (halfFastOK49 host180 tags180_4).symm).trans halfNumber180_49

theorem number180_Grams7 : (treeFast50 host180 tags180_4 + 0) = -1060451688327703068753105372564480000 := by
  rw [add_zero]
  exact ((treeFastOK50 host180 tags180_4).trans (halfFastOK50 host180 tags180_4).symm).trans halfNumber180_50

theorem number180_Grams8 : (treeFast51 host180 tags180_4 + 0) = -35232901203396700594783965769251840 := by
  rw [add_zero]
  exact ((treeFastOK51 host180 tags180_4).trans (halfFastOK51 host180 tags180_4).symm).trans halfNumber180_51

theorem number180_Grams9 : (symFast53 host180 tags180_3 + 0) = -78956342103259994361680017680076800 := by
  rw [add_zero]
  exact ((symFastOK53 host180 tags180_3).trans (halfFastOK53 host180 tags180_3).symm).trans halfNumber180_53

theorem number180_Grams10 : (symFast54 host180 tags180_3 + 0) = 483540652655622363772818511508275200 := by
  rw [add_zero]
  exact ((symFastOK54 host180 tags180_3).trans (halfFastOK54 host180 tags180_3).symm).trans halfNumber180_54

end Erdos23Certificate90H8Core
