import Erdos23Certificate90H8CoreHost087GramsMemoPure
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

private theorem computedSymm87 : Symmetric host87 := by
  have eq : host87 = Erdos23Enumeration.matrix 8 16834835 := Erdos23Certificate90H8.padded_eq 16834835 padding87 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number87_Grams0 : (treeFast38 host87 tags87_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host87 tags87_4).trans (halfFastOK38 host87 tags87_4).symm).trans halfNumber87_38

theorem number87_Grams1 : (treeFast41 host87 tags87_4 + 0) = 447234338789171694403601353168435200 := by
  rw [add_zero]
  exact ((treeFastOK41 host87 tags87_4).trans (halfFastOK41 host87 tags87_4).symm).trans halfNumber87_41

theorem number87_Grams2 : (symFast44 host87 tags87_2 + 0) = -8369366297400404344952217383731200 := by
  rw [add_zero]
  exact ((symFastOK44 host87 tags87_2).trans (quadFastOK44 host87 computedSymm87 tags87_2 tagOK87_2).symm).trans halfNumber87_44

theorem number87_Grams3 : (treeFast46 host87 tags87_4 + 0) = -660006588446286869167812527331962880 := by
  rw [add_zero]
  exact ((treeFastOK46 host87 tags87_4).trans (halfFastOK46 host87 tags87_4).symm).trans halfNumber87_46

theorem number87_Grams4 : (treeFast47 host87 tags87_4 + 0) = -26840796060208355413854200241315840 := by
  rw [add_zero]
  exact ((treeFastOK47 host87 tags87_4).trans (halfFastOK47 host87 tags87_4).symm).trans halfNumber87_47

theorem number87_Grams5 : (symFast48 host87 tags87_3 + 0) = 6598410571335407444125591492915200 := by
  rw [add_zero]
  exact ((symFastOK48 host87 tags87_3).trans (quadFastOK48 host87 computedSymm87 tags87_3 tagOK87_3).symm).trans halfNumber87_48

theorem number87_Grams6 : (treeFast49 host87 tags87_4 + 0) = -185311032925722370480989251595509760 := by
  rw [add_zero]
  exact ((treeFastOK49 host87 tags87_4).trans (halfFastOK49 host87 tags87_4).symm).trans halfNumber87_49

theorem number87_Grams7 : (treeFast50 host87 tags87_4 + 0) = 163653096227230410321473625991127040 := by
  rw [add_zero]
  exact ((treeFastOK50 host87 tags87_4).trans (halfFastOK50 host87 tags87_4).symm).trans halfNumber87_50

theorem number87_Grams8 : (treeFast51 host87 tags87_4 + 0) = -23503121759722530689062109105433600 := by
  rw [add_zero]
  exact ((treeFastOK51 host87 tags87_4).trans (boostFastOK51 host87 tags87_4).symm).trans halfNumber87_51

theorem number87_Grams9 : (symFast53 host87 tags87_3 + 0) = -116404168193041549283958579975475200 := by
  rw [add_zero]
  exact ((symFastOK53 host87 tags87_3).trans (quadFastOK53 host87 computedSymm87 tags87_3 tagOK87_3).symm).trans halfNumber87_53

theorem number87_Grams10 : (symFast54 host87 tags87_3 + 0) = -180454975914236096982169889626521600 := by
  rw [add_zero]
  exact ((symFastOK54 host87 tags87_3).trans (quadFastOK54 host87 computedSymm87 tags87_3 tagOK87_3).symm).trans halfNumber87_54

end Erdos23Certificate90H8Core
