import Erdos23Certificate90H8CoreHost343GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm343 : Symmetric host343 := by
  have eq : host343 = Erdos23Enumeration.matrix 8 4495795 := Erdos23Certificate90H8.padded_eq 4495795 padding343 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number343_Grams0 : (treeFast38 host343 tags343_4 + 0) = -150478708882613738289830880461844480 := by
  rw [add_zero]
  exact ((treeFastOK38 host343 tags343_4).trans (boostFastOK38 host343 tags343_4).symm).trans halfNumber343_38

theorem number343_Grams1 : (treeFast41 host343 tags343_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host343 tags343_4).trans (boostFastOK41 host343 tags343_4).symm).trans halfNumber343_41

theorem number343_Grams2 : (symFast44 host343 tags343_2 + 0) = -59196494366899268517552621182976000 := by
  rw [add_zero]
  exact ((symFastOK44 host343 tags343_2).trans (quadFastOK44 host343 computedSymm343 tags343_2 tagOK343_2).symm).trans halfNumber343_44

theorem number343_Grams3 : (treeFast46 host343 tags343_4 + 0) = 225362926269454238050744823133265920 := by
  rw [add_zero]
  exact ((treeFastOK46 host343 tags343_4).trans (halfFastOK46 host343 tags343_4).symm).trans halfNumber343_46

theorem number343_Grams4 : (treeFast47 host343 tags343_4 + 0) = -126253700650956442149225368762880000 := by
  rw [add_zero]
  exact ((treeFastOK47 host343 tags343_4).trans (boostFastOK47 host343 tags343_4).symm).trans halfNumber343_47

theorem number343_Grams5 : (symFast48 host343 tags343_3 + 0) = -144796608318892570648556859612979200 := by
  rw [add_zero]
  exact ((symFastOK48 host343 tags343_3).trans (quadFastOK48 host343 computedSymm343 tags343_3 tagOK343_3).symm).trans halfNumber343_48

theorem number343_Grams6 : (treeFast49 host343 tags343_4 + 0) = -1324198374029798461347473616870604800 := by
  rw [add_zero]
  exact ((treeFastOK49 host343 tags343_4).trans (boostFastOK49 host343 tags343_4).symm).trans halfNumber343_49

theorem number343_Grams7 : (treeFast50 host343 tags343_4 + 0) = 62543543945142179525938536910970880 := by
  rw [add_zero]
  exact ((treeFastOK50 host343 tags343_4).trans (halfFastOK50 host343 tags343_4).symm).trans halfNumber343_50

theorem number343_Grams8 : (treeFast51 host343 tags343_4 + 0) = -139223978494778166846624504317306880 := by
  rw [add_zero]
  exact ((treeFastOK51 host343 tags343_4).trans (boostFastOK51 host343 tags343_4).symm).trans halfNumber343_51

theorem number343_Grams9 : (symFast53 host343 tags343_3 + 0) = -54694064230716647600074655100518400 := by
  rw [add_zero]
  exact ((symFastOK53 host343 tags343_3).trans (quadFastOK53 host343 computedSymm343 tags343_3 tagOK343_3).symm).trans halfNumber343_53

theorem number343_Grams10 : (symFast54 host343 tags343_3 + 0) = 11731391045959465885888267105075200 := by
  rw [add_zero]
  exact ((symFastOK54 host343 tags343_3).trans (quadFastOK54 host343 computedSymm343 tags343_3 tagOK343_3).symm).trans halfNumber343_54

end Erdos23Certificate90H8Core
