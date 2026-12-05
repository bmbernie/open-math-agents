import Erdos23Certificate90H8CoreHost384GramsHalfPure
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

theorem number384_Grams0 : (treeFast38 host384 tags384_4 + 0) = -1444780043361216789454225775965224960 := by
  rw [add_zero]
  exact ((treeFastOK38 host384 tags384_4).trans (halfFastOK38 host384 tags384_4).symm).trans halfNumber384_38

theorem number384_Grams1 : (treeFast41 host384 tags384_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host384 tags384_4).trans (halfFastOK41 host384 tags384_4).symm).trans halfNumber384_41

theorem number384_Grams2 : (symFast44 host384 tags384_2 + 0) = 72573546695696896592103044692377600 := by
  rw [add_zero]
  exact ((symFastOK44 host384 tags384_2).trans (halfFastOK44 host384 tags384_2).symm).trans halfNumber384_44

theorem number384_Grams3 : (treeFast46 host384 tags384_4 + 0) = 576500609441222807186723333056634880 := by
  rw [add_zero]
  exact ((treeFastOK46 host384 tags384_4).trans (halfFastOK46 host384 tags384_4).symm).trans halfNumber384_46

theorem number384_Grams4 : (treeFast47 host384 tags384_4 + 0) = 27968736728013389259404231500001280 := by
  rw [add_zero]
  exact ((treeFastOK47 host384 tags384_4).trans (halfFastOK47 host384 tags384_4).symm).trans halfNumber384_47

theorem number384_Grams5 : (symFast48 host384 tags384_3 + 0) = 120740814811071716431403056407091200 := by
  rw [add_zero]
  exact ((symFastOK48 host384 tags384_3).trans (halfFastOK48 host384 tags384_3).symm).trans halfNumber384_48

theorem number384_Grams6 : (treeFast49 host384 tags384_4 + 0) = -702676518001337901395386447667527680 := by
  rw [add_zero]
  exact ((treeFastOK49 host384 tags384_4).trans (halfFastOK49 host384 tags384_4).symm).trans halfNumber384_49

theorem number384_Grams7 : (treeFast50 host384 tags384_4 + 0) = -77495179467481161388194761683107840 := by
  rw [add_zero]
  exact ((treeFastOK50 host384 tags384_4).trans (halfFastOK50 host384 tags384_4).symm).trans halfNumber384_50

theorem number384_Grams8 : (treeFast51 host384 tags384_4 + 0) = 221412506128318153937114473355089920 := by
  rw [add_zero]
  exact ((treeFastOK51 host384 tags384_4).trans (halfFastOK51 host384 tags384_4).symm).trans halfNumber384_51

theorem number384_Grams9 : (symFast53 host384 tags384_3 + 0) = -200050871329300255862686338397593600 := by
  rw [add_zero]
  exact ((symFastOK53 host384 tags384_3).trans (halfFastOK53 host384 tags384_3).symm).trans halfNumber384_53

theorem number384_Grams10 : (symFast54 host384 tags384_3 + 0) = 631540898163177205949224143991603200 := by
  rw [add_zero]
  exact ((symFastOK54 host384 tags384_3).trans (halfFastOK54 host384 tags384_3).symm).trans halfNumber384_54

end Erdos23Certificate90H8Core
