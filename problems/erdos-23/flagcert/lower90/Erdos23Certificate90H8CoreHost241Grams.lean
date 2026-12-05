import Erdos23Certificate90H8CoreHost241GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm241 : Symmetric host241 := by
  have eq : host241 = Erdos23Enumeration.matrix 8 33687667 := Erdos23Certificate90H8.padded_eq 33687667 padding241 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number241_Grams0 : (treeFast38 host241 tags241_4 + 0) = -94668567482132699471604373376378880 := by
  rw [add_zero]
  exact ((treeFastOK38 host241 tags241_4).trans (boostFastOK38 host241 tags241_4).symm).trans halfNumber241_38

theorem number241_Grams1 : (treeFast41 host241 tags241_4 + 0) = 199362869879338795513531812105553920 := by
  rw [add_zero]
  exact ((treeFastOK41 host241 tags241_4).trans (boostFastOK41 host241 tags241_4).symm).trans halfNumber241_41

theorem number241_Grams2 : (symFast44 host241 tags241_2 + 0) = 72443659323685141615089634246656000 := by
  rw [add_zero]
  exact ((symFastOK44 host241 tags241_2).trans (quadFastOK44 host241 computedSymm241 tags241_2 tagOK241_2).symm).trans halfNumber241_44

theorem number241_Grams3 : (treeFast46 host241 tags241_4 + 0) = -389514553728502942043391263664660480 := by
  rw [add_zero]
  exact ((treeFastOK46 host241 tags241_4).trans (halfFastOK46 host241 tags241_4).symm).trans halfNumber241_46

theorem number241_Grams4 : (treeFast47 host241 tags241_4 + 0) = -235409417278648566969463255487877120 := by
  rw [add_zero]
  exact ((treeFastOK47 host241 tags241_4).trans (boostFastOK47 host241 tags241_4).symm).trans halfNumber241_47

theorem number241_Grams5 : (symFast48 host241 tags241_3 + 0) = 136745557284150411389469862007961600 := by
  rw [add_zero]
  exact ((symFastOK48 host241 tags241_3).trans (quadFastOK48 host241 computedSymm241 tags241_3 tagOK241_3).symm).trans halfNumber241_48

theorem number241_Grams6 : (treeFast49 host241 tags241_4 + 0) = -318546474237471844471694144743342080 := by
  rw [add_zero]
  exact ((treeFastOK49 host241 tags241_4).trans (boostFastOK49 host241 tags241_4).symm).trans halfNumber241_49

theorem number241_Grams7 : (treeFast50 host241 tags241_4 + 0) = -5103116859316162948737672926822400 := by
  rw [add_zero]
  exact ((treeFastOK50 host241 tags241_4).trans (halfFastOK50 host241 tags241_4).symm).trans halfNumber241_50

theorem number241_Grams8 : (treeFast51 host241 tags241_4 + 0) = 22357811651011937687684277749775360 := by
  rw [add_zero]
  exact ((treeFastOK51 host241 tags241_4).trans (boostFastOK51 host241 tags241_4).symm).trans halfNumber241_51

theorem number241_Grams9 : (symFast53 host241 tags241_3 + 0) = 104565080636603287072284201427353600 := by
  rw [add_zero]
  exact ((symFastOK53 host241 tags241_3).trans (quadFastOK53 host241 computedSymm241 tags241_3 tagOK241_3).symm).trans halfNumber241_53

theorem number241_Grams10 : (symFast54 host241 tags241_3 + 0) = -202565533492719298255860310494412800 := by
  rw [add_zero]
  exact ((symFastOK54 host241 tags241_3).trans (quadFastOK54 host241 computedSymm241 tags241_3 tagOK241_3).symm).trans halfNumber241_54

end Erdos23Certificate90H8Core
