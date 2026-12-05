import Erdos23Certificate90H8CoreHost061GramsHalfPure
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

theorem number61_Grams0 : (treeFast38 host61 tags61_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host61 tags61_4).trans (halfFastOK38 host61 tags61_4).symm).trans halfNumber61_38

theorem number61_Grams1 : (treeFast41 host61 tags61_4 + 0) = -184936575624664831895514435293491200 := by
  rw [add_zero]
  exact ((treeFastOK41 host61 tags61_4).trans (halfFastOK41 host61 tags61_4).symm).trans halfNumber61_41

theorem number61_Grams2 : (symFast44 host61 tags61_2 + 0) = -19987155269138895826954321443225600 := by
  rw [add_zero]
  exact ((symFastOK44 host61 tags61_2).trans (halfFastOK44 host61 tags61_2).symm).trans halfNumber61_44

theorem number61_Grams3 : (treeFast46 host61 tags61_4 + 0) = 1233434541319107420436763273681448960 := by
  rw [add_zero]
  exact ((treeFastOK46 host61 tags61_4).trans (halfFastOK46 host61 tags61_4).symm).trans halfNumber61_46

theorem number61_Grams4 : (treeFast47 host61 tags61_4 + 0) = 22908706280854711617095903975239680 := by
  rw [add_zero]
  exact ((treeFastOK47 host61 tags61_4).trans (halfFastOK47 host61 tags61_4).symm).trans halfNumber61_47

theorem number61_Grams5 : (symFast48 host61 tags61_3 + 0) = -2702487146430973869315197676288000 := by
  rw [add_zero]
  exact ((symFastOK48 host61 tags61_3).trans (halfFastOK48 host61 tags61_3).symm).trans halfNumber61_48

theorem number61_Grams6 : (treeFast49 host61 tags61_4 + 0) = 340734159579086387968187848623943680 := by
  rw [add_zero]
  exact ((treeFastOK49 host61 tags61_4).trans (halfFastOK49 host61 tags61_4).symm).trans halfNumber61_49

theorem number61_Grams7 : (treeFast50 host61 tags61_4 + 0) = 330772997370546137860600633651630080 := by
  rw [add_zero]
  exact ((treeFastOK50 host61 tags61_4).trans (halfFastOK50 host61 tags61_4).symm).trans halfNumber61_50

theorem number61_Grams8 : (treeFast51 host61 tags61_4 + 0) = 24027454091256971050446783819494400 := by
  rw [add_zero]
  exact ((treeFastOK51 host61 tags61_4).trans (halfFastOK51 host61 tags61_4).symm).trans halfNumber61_51

theorem number61_Grams9 : (symFast53 host61 tags61_3 + 0) = 73549892068004446387345335064320000 := by
  rw [add_zero]
  exact ((symFastOK53 host61 tags61_3).trans (halfFastOK53 host61 tags61_3).symm).trans halfNumber61_53

theorem number61_Grams10 : (symFast54 host61 tags61_3 + 0) = -111511920827897695942119349213593600 := by
  rw [add_zero]
  exact ((symFastOK54 host61 tags61_3).trans (halfFastOK54 host61 tags61_3).symm).trans halfNumber61_54

end Erdos23Certificate90H8Core
