import Erdos23Certificate90H8CoreHost116GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm116 : Symmetric host116 := by
  have eq : host116 = Erdos23Enumeration.matrix 8 34579 := Erdos23Certificate90H8.padded_eq 34579 padding116 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number116_Grams0 : (treeFast38 host116 tags116_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host116 tags116_4).trans (boostFastOK38 host116 tags116_4).symm).trans halfNumber116_38

theorem number116_Grams1 : (treeFast41 host116 tags116_4 + 0) = -769362038445331970776184985907200 := by
  rw [add_zero]
  exact ((treeFastOK41 host116 tags116_4).trans (boostFastOK41 host116 tags116_4).symm).trans halfNumber116_41

theorem number116_Grams2 : (symFast44 host116 tags116_2 + 0) = -66070499444808578042449212127641600 := by
  rw [add_zero]
  exact ((symFastOK44 host116 tags116_2).trans (quadFastOK44 host116 computedSymm116 tags116_2 tagOK116_2).symm).trans halfNumber116_44

theorem number116_Grams3 : (treeFast46 host116 tags116_4 + 0) = 1800193896274016857400943171420303360 := by
  rw [add_zero]
  exact ((treeFastOK46 host116 tags116_4).trans (halfFastOK46 host116 tags116_4).symm).trans halfNumber116_46

theorem number116_Grams4 : (treeFast47 host116 tags116_4 + 0) = 62799762947300242579761633216921600 := by
  rw [add_zero]
  exact ((treeFastOK47 host116 tags116_4).trans (boostFastOK47 host116 tags116_4).symm).trans halfNumber116_47

theorem number116_Grams5 : (symFast48 host116 tags116_3 + 0) = -44117378114137404525894912587366400 := by
  rw [add_zero]
  exact ((symFastOK48 host116 tags116_3).trans (quadFastOK48 host116 computedSymm116 tags116_3 tagOK116_3).symm).trans halfNumber116_48

theorem number116_Grams6 : (treeFast49 host116 tags116_4 + 0) = -692923850571987457255342593440501760 := by
  rw [add_zero]
  exact ((treeFastOK49 host116 tags116_4).trans (boostFastOK49 host116 tags116_4).symm).trans halfNumber116_49

theorem number116_Grams7 : (treeFast50 host116 tags116_4 + 0) = -560861590961905554533752256304107520 := by
  rw [add_zero]
  exact ((treeFastOK50 host116 tags116_4).trans (halfFastOK50 host116 tags116_4).symm).trans halfNumber116_50

theorem number116_Grams8 : (treeFast51 host116 tags116_4 + 0) = -166480324037806550801465109018132480 := by
  rw [add_zero]
  exact ((treeFastOK51 host116 tags116_4).trans (boostFastOK51 host116 tags116_4).symm).trans halfNumber116_51

theorem number116_Grams9 : (symFast53 host116 tags116_3 + 0) = -92601858192208062840658266560409600 := by
  rw [add_zero]
  exact ((symFastOK53 host116 tags116_3).trans (quadFastOK53 host116 computedSymm116 tags116_3 tagOK116_3).symm).trans halfNumber116_53

theorem number116_Grams10 : (symFast54 host116 tags116_3 + 0) = 112151246286455785790538711824793600 := by
  rw [add_zero]
  exact ((symFastOK54 host116 tags116_3).trans (quadFastOK54 host116 computedSymm116 tags116_3 tagOK116_3).symm).trans halfNumber116_54

end Erdos23Certificate90H8Core
