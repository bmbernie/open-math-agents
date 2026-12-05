import Erdos23Certificate90H8CoreHost093GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm93 : Symmetric host93 := by
  have eq : host93 = Erdos23Enumeration.matrix 8 2318611 := Erdos23Certificate90H8.padded_eq 2318611 padding93 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number93_Grams0 : (treeFast38 host93 tags93_4 + 0) = -90374981929006009811806545801615360 := by
  rw [add_zero]
  exact ((treeFastOK38 host93 tags93_4).trans (boostFastOK38 host93 tags93_4).symm).trans halfNumber93_38

theorem number93_Grams1 : (treeFast41 host93 tags93_4 + 0) = 674242983863009020462692577015941120 := by
  rw [add_zero]
  exact ((treeFastOK41 host93 tags93_4).trans (boostFastOK41 host93 tags93_4).symm).trans halfNumber93_41

theorem number93_Grams2 : (symFast44 host93 tags93_2 + 0) = -10087033872784956256616725271347200 := by
  rw [add_zero]
  exact ((symFastOK44 host93 tags93_2).trans (quadFastOK44 host93 computedSymm93 tags93_2 tagOK93_2).symm).trans halfNumber93_44

theorem number93_Grams3 : (treeFast46 host93 tags93_4 + 0) = -256996746803822180699108155185745920 := by
  rw [add_zero]
  exact ((treeFastOK46 host93 tags93_4).trans (halfFastOK46 host93 tags93_4).symm).trans halfNumber93_46

theorem number93_Grams4 : (treeFast47 host93 tags93_4 + 0) = 321150067800306003853315237753036800 := by
  rw [add_zero]
  exact ((treeFastOK47 host93 tags93_4).trans (boostFastOK47 host93 tags93_4).symm).trans halfNumber93_47

theorem number93_Grams5 : (symFast48 host93 tags93_3 + 0) = 84020686323662581850672607475814400 := by
  rw [add_zero]
  exact ((symFastOK48 host93 tags93_3).trans (quadFastOK48 host93 computedSymm93 tags93_3 tagOK93_3).symm).trans halfNumber93_48

theorem number93_Grams6 : (treeFast49 host93 tags93_4 + 0) = 784412644780656527813943642653736960 := by
  rw [add_zero]
  exact ((treeFastOK49 host93 tags93_4).trans (boostFastOK49 host93 tags93_4).symm).trans halfNumber93_49

theorem number93_Grams7 : (treeFast50 host93 tags93_4 + 0) = -66917871659993131100065958069944320 := by
  rw [add_zero]
  exact ((treeFastOK50 host93 tags93_4).trans (halfFastOK50 host93 tags93_4).symm).trans halfNumber93_50

theorem number93_Grams8 : (treeFast51 host93 tags93_4 + 0) = -33760345438126260122972242886476800 := by
  rw [add_zero]
  exact ((treeFastOK51 host93 tags93_4).trans (boostFastOK51 host93 tags93_4).symm).trans halfNumber93_51

theorem number93_Grams9 : (symFast53 host93 tags93_3 + 0) = 13903521988791455850573710623641600 := by
  rw [add_zero]
  exact ((symFastOK53 host93 tags93_3).trans (quadFastOK53 host93 computedSymm93 tags93_3 tagOK93_3).symm).trans halfNumber93_53

theorem number93_Grams10 : (symFast54 host93 tags93_3 + 0) = 152600784367097219842246867874611200 := by
  rw [add_zero]
  exact ((symFastOK54 host93 tags93_3).trans (quadFastOK54 host93 computedSymm93 tags93_3 tagOK93_3).symm).trans halfNumber93_54

end Erdos23Certificate90H8Core
