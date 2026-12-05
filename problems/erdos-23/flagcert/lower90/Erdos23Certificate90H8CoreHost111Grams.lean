import Erdos23Certificate90H8CoreHost111GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm111 : Symmetric host111 := by
  have eq : host111 = Erdos23Enumeration.matrix 8 787 := Erdos23Certificate90H8.padded_eq 787 padding111 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number111_Grams0 : (treeFast38 host111 tags111_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host111 tags111_4).trans (boostFastOK38 host111 tags111_4).symm).trans halfNumber111_38

theorem number111_Grams1 : (treeFast41 host111 tags111_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host111 tags111_4).trans (boostFastOK41 host111 tags111_4).symm).trans halfNumber111_41

theorem number111_Grams2 : (symFast44 host111 tags111_2 + 0) = -114342704970570030044623615746048000 := by
  rw [add_zero]
  exact ((symFastOK44 host111 tags111_2).trans (quadFastOK44 host111 computedSymm111 tags111_2 tagOK111_2).symm).trans halfNumber111_44

theorem number111_Grams3 : (treeFast46 host111 tags111_4 + 0) = -11233985850378698705745909979978137600 := by
  rw [add_zero]
  exact ((treeFastOK46 host111 tags111_4).trans (halfFastOK46 host111 tags111_4).symm).trans halfNumber111_46

theorem number111_Grams4 : (treeFast47 host111 tags111_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK47 host111 tags111_4).trans (boostFastOK47 host111 tags111_4).symm).trans halfNumber111_47

theorem number111_Grams5 : (symFast48 host111 tags111_3 + 0) = -320058430496695567886886156953088000 := by
  rw [add_zero]
  exact ((symFastOK48 host111 tags111_3).trans (quadFastOK48 host111 computedSymm111 tags111_3 tagOK111_3).symm).trans halfNumber111_48

theorem number111_Grams6 : (treeFast49 host111 tags111_4 + 0) = 3510392913932813595444474321808896000 := by
  rw [add_zero]
  exact ((treeFastOK49 host111 tags111_4).trans (boostFastOK49 host111 tags111_4).symm).trans halfNumber111_49

theorem number111_Grams7 : (treeFast50 host111 tags111_4 + 0) = 114563342486753836483363018315776000 := by
  rw [add_zero]
  exact ((treeFastOK50 host111 tags111_4).trans (halfFastOK50 host111 tags111_4).symm).trans halfNumber111_50

theorem number111_Grams8 : (treeFast51 host111 tags111_4 + 0) = 324116103890769556141205917511270400 := by
  rw [add_zero]
  exact ((treeFastOK51 host111 tags111_4).trans (boostFastOK51 host111 tags111_4).symm).trans halfNumber111_51

theorem number111_Grams9 : (symFast53 host111 tags111_3 + 0) = 52999733015215913462520092790528000 := by
  rw [add_zero]
  exact ((symFastOK53 host111 tags111_3).trans (quadFastOK53 host111 computedSymm111 tags111_3 tagOK111_3).symm).trans halfNumber111_53

theorem number111_Grams10 : (symFast54 host111 tags111_3 + 0) = 141048216221868351063753437011968000 := by
  rw [add_zero]
  exact ((symFastOK54 host111 tags111_3).trans (quadFastOK54 host111 computedSymm111 tags111_3 tagOK111_3).symm).trans halfNumber111_54

end Erdos23Certificate90H8Core
