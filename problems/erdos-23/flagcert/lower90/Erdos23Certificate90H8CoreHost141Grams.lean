import Erdos23Certificate90H8CoreHost141GramsMemoPureB38B41B47B49B510
import Erdos23Certificate90H8CoreHost141GramsMemoPureB38B41B47B49B511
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

private theorem computedSymm141 : Symmetric host141 := by
  have eq : host141 = Erdos23Enumeration.matrix 8 72419091 := Erdos23Certificate90H8.padded_eq 72419091 padding141 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number141_Grams0 : (treeFast38 host141 tags141_4 + 0) = 215171390963883671836337327923814400 := by
  rw [add_zero]
  exact ((treeFastOK38 host141 tags141_4).trans (boostFastOK38 host141 tags141_4).symm).trans halfNumber141_38

theorem number141_Grams1 : (treeFast41 host141 tags141_4 + 0) = -1102051271511587496964959248245217280 := by
  rw [add_zero]
  exact ((treeFastOK41 host141 tags141_4).trans (boostFastOK41 host141 tags141_4).symm).trans halfNumber141_41

theorem number141_Grams2 : (symFast44 host141 tags141_2 + 0) = -52462743596736914105007150469939200 := by
  rw [add_zero]
  exact ((symFastOK44 host141 tags141_2).trans (quadFastOK44 host141 computedSymm141 tags141_2 tagOK141_2).symm).trans halfNumber141_44

theorem number141_Grams3 : (treeFast46 host141 tags141_4 + 0) = 651649895180349784433283374648156160 := by
  rw [add_zero]
  exact ((treeFastOK46 host141 tags141_4).trans (halfFastOK46 host141 tags141_4).symm).trans halfNumber141_46

theorem number141_Grams4 : (treeFast47 host141 tags141_4 + 0) = -249691549754999345403631045839759360 := by
  rw [add_zero]
  exact ((treeFastOK47 host141 tags141_4).trans (boostFastOK47 host141 tags141_4).symm).trans halfNumber141_47

theorem number141_Grams5 : (symFast48 host141 tags141_3 + 0) = -4360571519734164085114150830643200 := by
  rw [add_zero]
  exact ((symFastOK48 host141 tags141_3).trans (quadFastOK48 host141 computedSymm141 tags141_3 tagOK141_3).symm).trans halfNumber141_48

theorem number141_Grams6 : (treeFast49 host141 tags141_4 + 0) = -317515861462353600358402649582284800 := by
  rw [add_zero]
  exact ((treeFastOK49 host141 tags141_4).trans (boostFastOK49 host141 tags141_4).symm).trans halfNumber141_49

theorem number141_Grams7 : (treeFast50 host141 tags141_4 + 0) = 939662025519164088883472307118080000 := by
  rw [add_zero]
  exact ((treeFastOK50 host141 tags141_4).trans (halfFastOK50 host141 tags141_4).symm).trans halfNumber141_50

theorem number141_Grams8 : (treeFast51 host141 tags141_4 + 0) = 24963611416211305698233606020085760 := by
  rw [add_zero]
  exact ((treeFastOK51 host141 tags141_4).trans (boostFastOK51 host141 tags141_4).symm).trans halfNumber141_51

theorem number141_Grams9 : (symFast53 host141 tags141_3 + 0) = 92416540606789217721889298993049600 := by
  rw [add_zero]
  exact ((symFastOK53 host141 tags141_3).trans (quadFastOK53 host141 computedSymm141 tags141_3 tagOK141_3).symm).trans halfNumber141_53

theorem number141_Grams10 : (symFast54 host141 tags141_3 + 0) = 476830195900654335810823722177331200 := by
  rw [add_zero]
  exact ((symFastOK54 host141 tags141_3).trans (quadFastOK54 host141 computedSymm141 tags141_3 tagOK141_3).symm).trans halfNumber141_54

end Erdos23Certificate90H8Core
