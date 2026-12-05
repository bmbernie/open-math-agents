import Erdos23Certificate90H8CoreHost243GramsMemoPureB38B41B47B51
import Erdos23Certificate90H8CoreBoost38Proof
import Erdos23Certificate90H8CoreBoost41Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreBoost47Proof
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

private theorem computedSymm243 : Symmetric host243 := by
  have eq : host243 = Erdos23Enumeration.matrix 8 526451 := Erdos23Certificate90H8.padded_eq 526451 padding243 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number243_Grams0 : (treeFast38 host243 tags243_4 + 0) = -23602879939148573552736786894136320 := by
  rw [add_zero]
  exact ((treeFastOK38 host243 tags243_4).trans (boostFastOK38 host243 tags243_4).symm).trans halfNumber243_38

theorem number243_Grams1 : (treeFast41 host243 tags243_4 + 0) = 26522412296455561936608126152110080 := by
  rw [add_zero]
  exact ((treeFastOK41 host243 tags243_4).trans (boostFastOK41 host243 tags243_4).symm).trans halfNumber243_41

theorem number243_Grams2 : (symFast44 host243 tags243_2 + 0) = 12275206836567495718507657283174400 := by
  rw [add_zero]
  exact ((symFastOK44 host243 tags243_2).trans (quadFastOK44 host243 computedSymm243 tags243_2 tagOK243_2).symm).trans halfNumber243_44

theorem number243_Grams3 : (treeFast46 host243 tags243_4 + 0) = -678791110276005757396236865883750400 := by
  rw [add_zero]
  exact ((treeFastOK46 host243 tags243_4).trans (halfFastOK46 host243 tags243_4).symm).trans halfNumber243_46

theorem number243_Grams4 : (treeFast47 host243 tags243_4 + 0) = -137243730174901726014245270655129600 := by
  rw [add_zero]
  exact ((treeFastOK47 host243 tags243_4).trans (boostFastOK47 host243 tags243_4).symm).trans halfNumber243_47

theorem number243_Grams5 : (symFast48 host243 tags243_3 + 0) = -14156196178773310545005292006144000 := by
  rw [add_zero]
  exact ((symFastOK48 host243 tags243_3).trans (quadFastOK48 host243 computedSymm243 tags243_3 tagOK243_3).symm).trans halfNumber243_48

theorem number243_Grams6 : (treeFast49 host243 tags243_4 + 0) = -191478163767719219936972412080578560 := by
  rw [add_zero]
  exact ((treeFastOK49 host243 tags243_4).trans (halfFastOK49 host243 tags243_4).symm).trans halfNumber243_49

theorem number243_Grams7 : (treeFast50 host243 tags243_4 + 0) = -579822489453368137796579597953167360 := by
  rw [add_zero]
  exact ((treeFastOK50 host243 tags243_4).trans (halfFastOK50 host243 tags243_4).symm).trans halfNumber243_50

theorem number243_Grams8 : (treeFast51 host243 tags243_4 + 0) = -45430572241387503969674020437895680 := by
  rw [add_zero]
  exact ((treeFastOK51 host243 tags243_4).trans (boostFastOK51 host243 tags243_4).symm).trans halfNumber243_51

theorem number243_Grams9 : (symFast53 host243 tags243_3 + 0) = 72207112088803866013387612966809600 := by
  rw [add_zero]
  exact ((symFastOK53 host243 tags243_3).trans (quadFastOK53 host243 computedSymm243 tags243_3 tagOK243_3).symm).trans halfNumber243_53

theorem number243_Grams10 : (symFast54 host243 tags243_3 + 0) = -55974026549294498172684562985779200 := by
  rw [add_zero]
  exact ((symFastOK54 host243 tags243_3).trans (quadFastOK54 host243 computedSymm243 tags243_3 tagOK243_3).symm).trans halfNumber243_54

end Erdos23Certificate90H8Core
