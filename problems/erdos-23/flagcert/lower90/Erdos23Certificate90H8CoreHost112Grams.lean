import Erdos23Certificate90H8CoreHost112GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm112 : Symmetric host112 := by
  have eq : host112 = Erdos23Enumeration.matrix 8 1049363 := Erdos23Certificate90H8.padded_eq 1049363 padding112 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number112_Grams0 : (treeFast38 host112 tags112_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host112 tags112_4).trans (boostFastOK38 host112 tags112_4).symm).trans halfNumber112_38

theorem number112_Grams1 : (treeFast41 host112 tags112_4 + 0) = 393624287473557751449794831112652800 := by
  rw [add_zero]
  exact ((treeFastOK41 host112 tags112_4).trans (boostFastOK41 host112 tags112_4).symm).trans halfNumber112_41

theorem number112_Grams2 : (symFast44 host112 tags112_2 + 0) = -114342704970570030044623615746048000 := by
  rw [add_zero]
  exact ((symFastOK44 host112 tags112_2).trans (quadFastOK44 host112 computedSymm112 tags112_2 tagOK112_2).symm).trans halfNumber112_44

theorem number112_Grams3 : (treeFast46 host112 tags112_4 + 0) = -6301187417068870382038860176420352000 := by
  rw [add_zero]
  exact ((treeFastOK46 host112 tags112_4).trans (halfFastOK46 host112 tags112_4).symm).trans halfNumber112_46

theorem number112_Grams4 : (treeFast47 host112 tags112_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK47 host112 tags112_4).trans (boostFastOK47 host112 tags112_4).symm).trans halfNumber112_47

theorem number112_Grams5 : (symFast48 host112 tags112_3 + 0) = -320058430496695567886886156953088000 := by
  rw [add_zero]
  exact ((symFastOK48 host112 tags112_3).trans (quadFastOK48 host112 computedSymm112 tags112_3 tagOK112_3).symm).trans halfNumber112_48

theorem number112_Grams6 : (treeFast49 host112 tags112_4 + 0) = 1095792067581977001298355105644339200 := by
  rw [add_zero]
  exact ((treeFastOK49 host112 tags112_4).trans (boostFastOK49 host112 tags112_4).symm).trans halfNumber112_49

theorem number112_Grams7 : (treeFast50 host112 tags112_4 + 0) = -150324350465835041193350520640819200 := by
  rw [add_zero]
  exact ((treeFastOK50 host112 tags112_4).trans (halfFastOK50 host112 tags112_4).symm).trans halfNumber112_50

theorem number112_Grams8 : (treeFast51 host112 tags112_4 + 0) = -144020512625046517023362749216358400 := by
  rw [add_zero]
  exact ((treeFastOK51 host112 tags112_4).trans (boostFastOK51 host112 tags112_4).symm).trans halfNumber112_51

theorem number112_Grams9 : (symFast53 host112 tags112_3 + 0) = -87242006267062773066018318772224000 := by
  rw [add_zero]
  exact ((symFastOK53 host112 tags112_3).trans (quadFastOK53 host112 computedSymm112 tags112_3 tagOK112_3).symm).trans halfNumber112_53

theorem number112_Grams10 : (symFast54 host112 tags112_3 + 0) = -352653086608985416192684793929728000 := by
  rw [add_zero]
  exact ((symFastOK54 host112 tags112_3).trans (quadFastOK54 host112 computedSymm112 tags112_3 tagOK112_3).symm).trans halfNumber112_54

end Erdos23Certificate90H8Core
