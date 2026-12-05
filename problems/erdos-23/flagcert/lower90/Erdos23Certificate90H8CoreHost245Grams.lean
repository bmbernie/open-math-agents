import Erdos23Certificate90H8CoreHost245GramsMemoPure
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

private theorem computedSymm245 : Symmetric host245 := by
  have eq : host245 = Erdos23Enumeration.matrix 8 67635315 := Erdos23Certificate90H8.padded_eq 67635315 padding245 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number245_Grams0 : (treeFast38 host245 tags245_4 + 0) = -121123519978626701841124217055651840 := by
  rw [add_zero]
  exact ((treeFastOK38 host245 tags245_4).trans (halfFastOK38 host245 tags245_4).symm).trans halfNumber245_38

theorem number245_Grams1 : (treeFast41 host245 tags245_4 + 0) = 443949652004581582934402394468864000 := by
  rw [add_zero]
  exact ((treeFastOK41 host245 tags245_4).trans (halfFastOK41 host245 tags245_4).symm).trans halfNumber245_41

theorem number245_Grams2 : (symFast44 host245 tags245_2 + 0) = -14158518157837318058275924721664000 := by
  rw [add_zero]
  exact ((symFastOK44 host245 tags245_2).trans (quadFastOK44 host245 computedSymm245 tags245_2 tagOK245_2).symm).trans halfNumber245_44

theorem number245_Grams3 : (treeFast46 host245 tags245_4 + 0) = 431859143680936674438775604782694400 := by
  rw [add_zero]
  exact ((treeFastOK46 host245 tags245_4).trans (halfFastOK46 host245 tags245_4).symm).trans halfNumber245_46

theorem number245_Grams4 : (treeFast47 host245 tags245_4 + 0) = -105503469451552755387703680151265280 := by
  rw [add_zero]
  exact ((treeFastOK47 host245 tags245_4).trans (halfFastOK47 host245 tags245_4).symm).trans halfNumber245_47

theorem number245_Grams5 : (symFast48 host245 tags245_3 + 0) = -87117089472792155772116915873587200 := by
  rw [add_zero]
  exact ((symFastOK48 host245 tags245_3).trans (quadFastOK48 host245 computedSymm245 tags245_3 tagOK245_3).symm).trans halfNumber245_48

theorem number245_Grams6 : (treeFast49 host245 tags245_4 + 0) = -558462383470295955809864043564441600 := by
  rw [add_zero]
  exact ((treeFastOK49 host245 tags245_4).trans (halfFastOK49 host245 tags245_4).symm).trans halfNumber245_49

theorem number245_Grams7 : (treeFast50 host245 tags245_4 + 0) = -839222283944150489641995442187919360 := by
  rw [add_zero]
  exact ((treeFastOK50 host245 tags245_4).trans (halfFastOK50 host245 tags245_4).symm).trans halfNumber245_50

theorem number245_Grams8 : (treeFast51 host245 tags245_4 + 0) = -53413005014865349461391694958136320 := by
  rw [add_zero]
  exact ((treeFastOK51 host245 tags245_4).trans (boostFastOK51 host245 tags245_4).symm).trans halfNumber245_51

theorem number245_Grams9 : (symFast53 host245 tags245_3 + 0) = 92101562248464785996371825774387200 := by
  rw [add_zero]
  exact ((symFastOK53 host245 tags245_3).trans (quadFastOK53 host245 computedSymm245 tags245_3 tagOK245_3).symm).trans halfNumber245_53

theorem number245_Grams10 : (symFast54 host245 tags245_3 + 0) = -274003504668303027596358195452313600 := by
  rw [add_zero]
  exact ((symFastOK54 host245 tags245_3).trans (quadFastOK54 host245 computedSymm245 tags245_3 tagOK245_3).symm).trans halfNumber245_54

end Erdos23Certificate90H8Core
