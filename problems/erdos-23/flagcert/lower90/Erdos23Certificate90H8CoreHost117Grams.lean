import Erdos23Certificate90H8CoreHost117GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm117 : Symmetric host117 := by
  have eq : host117 = Erdos23Enumeration.matrix 8 2131731 := Erdos23Certificate90H8.padded_eq 2131731 padding117 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number117_Grams0 : (treeFast38 host117 tags117_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host117 tags117_4).trans (boostFastOK38 host117 tags117_4).symm).trans halfNumber117_38

theorem number117_Grams1 : (treeFast41 host117 tags117_4 + 0) = -337547178545734908944821076572569600 := by
  rw [add_zero]
  exact ((treeFastOK41 host117 tags117_4).trans (boostFastOK41 host117 tags117_4).symm).trans halfNumber117_41

theorem number117_Grams2 : (symFast44 host117 tags117_2 + 0) = -181683361834459429619381689737216000 := by
  rw [add_zero]
  exact ((symFastOK44 host117 tags117_2).trans (quadFastOK44 host117 computedSymm117 tags117_2 tagOK117_2).symm).trans halfNumber117_44

theorem number117_Grams3 : (treeFast46 host117 tags117_4 + 0) = 3047068704503843848302262568277442560 := by
  rw [add_zero]
  exact ((treeFastOK46 host117 tags117_4).trans (halfFastOK46 host117 tags117_4).symm).trans halfNumber117_46

theorem number117_Grams4 : (treeFast47 host117 tags117_4 + 0) = 530037638206765285352378822399692800 := by
  rw [add_zero]
  exact ((treeFastOK47 host117 tags117_4).trans (boostFastOK47 host117 tags117_4).symm).trans halfNumber117_47

theorem number117_Grams5 : (symFast48 host117 tags117_3 + 0) = 48287566960189858317551408552448000 := by
  rw [add_zero]
  exact ((symFastOK48 host117 tags117_3).trans (quadFastOK48 host117 computedSymm117 tags117_3 tagOK117_3).symm).trans halfNumber117_48

theorem number117_Grams6 : (treeFast49 host117 tags117_4 + 0) = -1631902325251563908035354006576865280 := by
  rw [add_zero]
  exact ((treeFastOK49 host117 tags117_4).trans (boostFastOK49 host117 tags117_4).symm).trans halfNumber117_49

theorem number117_Grams7 : (treeFast50 host117 tags117_4 + 0) = -644455981801842018654497759516344320 := by
  rw [add_zero]
  exact ((treeFastOK50 host117 tags117_4).trans (halfFastOK50 host117 tags117_4).symm).trans halfNumber117_50

theorem number117_Grams8 : (treeFast51 host117 tags117_4 + 0) = -25084682172795300655987666860134400 := by
  rw [add_zero]
  exact ((treeFastOK51 host117 tags117_4).trans (boostFastOK51 host117 tags117_4).symm).trans halfNumber117_51

theorem number117_Grams9 : (symFast53 host117 tags117_3 + 0) = 125628508480142846641761603486720000 := by
  rw [add_zero]
  exact ((symFastOK53 host117 tags117_3).trans (quadFastOK53 host117 computedSymm117 tags117_3 tagOK117_3).symm).trans halfNumber117_53

theorem number117_Grams10 : (symFast54 host117 tags117_3 + 0) = 864397917892278730526774201376768000 := by
  rw [add_zero]
  exact ((symFastOK54 host117 tags117_3).trans (quadFastOK54 host117 computedSymm117 tags117_3 tagOK117_3).symm).trans halfNumber117_54

end Erdos23Certificate90H8Core
