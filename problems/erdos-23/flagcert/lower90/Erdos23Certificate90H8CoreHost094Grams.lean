import Erdos23Certificate90H8CoreHost094GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm94 : Symmetric host94 := by
  have eq : host94 = Erdos23Enumeration.matrix 8 4415763 := Erdos23Certificate90H8.padded_eq 4415763 padding94 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number94_Grams0 : (treeFast38 host94 tags94_4 + 0) = 77555844307150788569503601322178560 := by
  rw [add_zero]
  exact ((treeFastOK38 host94 tags94_4).trans (boostFastOK38 host94 tags94_4).symm).trans halfNumber94_38

theorem number94_Grams1 : (treeFast41 host94 tags94_4 + 0) = -243298223055861319815678721623767040 := by
  rw [add_zero]
  exact ((treeFastOK41 host94 tags94_4).trans (boostFastOK41 host94 tags94_4).symm).trans halfNumber94_41

theorem number94_Grams2 : (symFast44 host94 tags94_2 + 0) = -59207105200805331942202880945356800 := by
  rw [add_zero]
  exact ((symFastOK44 host94 tags94_2).trans (quadFastOK44 host94 computedSymm94 tags94_2 tagOK94_2).symm).trans halfNumber94_44

theorem number94_Grams3 : (treeFast46 host94 tags94_4 + 0) = -73927409922899951995174715099136000 := by
  rw [add_zero]
  exact ((treeFastOK46 host94 tags94_4).trans (halfFastOK46 host94 tags94_4).symm).trans halfNumber94_46

theorem number94_Grams4 : (treeFast47 host94 tags94_4 + 0) = -129553583562481781776451752125480960 := by
  rw [add_zero]
  exact ((treeFastOK47 host94 tags94_4).trans (boostFastOK47 host94 tags94_4).symm).trans halfNumber94_47

theorem number94_Grams5 : (symFast48 host94 tags94_3 + 0) = -39509144050489029742890228382310400 := by
  rw [add_zero]
  exact ((symFastOK48 host94 tags94_3).trans (quadFastOK48 host94 computedSymm94 tags94_3 tagOK94_3).symm).trans halfNumber94_48

theorem number94_Grams6 : (treeFast49 host94 tags94_4 + 0) = -241711192490275945672598591287234560 := by
  rw [add_zero]
  exact ((treeFastOK49 host94 tags94_4).trans (boostFastOK49 host94 tags94_4).symm).trans halfNumber94_49

theorem number94_Grams7 : (treeFast50 host94 tags94_4 + 0) = 344536318525414515167213117474918400 := by
  rw [add_zero]
  exact ((treeFastOK50 host94 tags94_4).trans (halfFastOK50 host94 tags94_4).symm).trans halfNumber94_50

theorem number94_Grams8 : (treeFast51 host94 tags94_4 + 0) = 15511920950554185801500800444892160 := by
  rw [add_zero]
  exact ((treeFastOK51 host94 tags94_4).trans (boostFastOK51 host94 tags94_4).symm).trans halfNumber94_51

theorem number94_Grams9 : (symFast53 host94 tags94_3 + 0) = -37365007500159728386390685426534400 := by
  rw [add_zero]
  exact ((symFastOK53 host94 tags94_3).trans (quadFastOK53 host94 computedSymm94 tags94_3 tagOK94_3).symm).trans halfNumber94_53

theorem number94_Grams10 : (symFast54 host94 tags94_3 + 0) = 103856223846799917344676067246080000 := by
  rw [add_zero]
  exact ((symFastOK54 host94 tags94_3).trans (quadFastOK54 host94 computedSymm94 tags94_3 tagOK94_3).symm).trans halfNumber94_54

end Erdos23Certificate90H8Core
