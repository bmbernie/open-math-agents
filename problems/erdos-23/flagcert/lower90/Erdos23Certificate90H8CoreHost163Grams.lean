import Erdos23Certificate90H8CoreHost163GramsMemoPureB38B41B47B49B510
import Erdos23Certificate90H8CoreHost163GramsMemoPureB38B41B47B49B511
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

private theorem computedSymm163 : Symmetric host163 := by
  have eq : host163 = Erdos23Enumeration.matrix 8 16980755 := Erdos23Certificate90H8.padded_eq 16980755 padding163 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number163_Grams0 : (treeFast38 host163 tags163_4 + 0) = -97750043039417606332565596488990720 := by
  rw [add_zero]
  exact ((treeFastOK38 host163 tags163_4).trans (boostFastOK38 host163 tags163_4).symm).trans halfNumber163_38

theorem number163_Grams1 : (treeFast41 host163 tags163_4 + 0) = -1401480868566810703747537675059517440 := by
  rw [add_zero]
  exact ((treeFastOK41 host163 tags163_4).trans (boostFastOK41 host163 tags163_4).symm).trans halfNumber163_41

theorem number163_Grams2 : (symFast44 host163 tags163_2 + 0) = 14924691607966757484027765276672000 := by
  rw [add_zero]
  exact ((symFastOK44 host163 tags163_2).trans (quadFastOK44 host163 computedSymm163 tags163_2 tagOK163_2).symm).trans halfNumber163_44

theorem number163_Grams3 : (treeFast46 host163 tags163_4 + 0) = -549269134574577934856571335335034880 := by
  rw [add_zero]
  exact ((treeFastOK46 host163 tags163_4).trans (halfFastOK46 host163 tags163_4).symm).trans halfNumber163_46

theorem number163_Grams4 : (treeFast47 host163 tags163_4 + 0) = 227262266954907104202858913997721600 := by
  rw [add_zero]
  exact ((treeFastOK47 host163 tags163_4).trans (boostFastOK47 host163 tags163_4).symm).trans halfNumber163_47

theorem number163_Grams5 : (symFast48 host163 tags163_3 + 0) = -264466999538072808350191543724083200 := by
  rw [add_zero]
  exact ((symFastOK48 host163 tags163_3).trans (quadFastOK48 host163 computedSymm163 tags163_3 tagOK163_3).symm).trans halfNumber163_48

theorem number163_Grams6 : (treeFast49 host163 tags163_4 + 0) = 95122218727135145468358990005760000 := by
  rw [add_zero]
  exact ((treeFastOK49 host163 tags163_4).trans (boostFastOK49 host163 tags163_4).symm).trans halfNumber163_49

theorem number163_Grams7 : (treeFast50 host163 tags163_4 + 0) = -603679496660268589450685905905438720 := by
  rw [add_zero]
  exact ((treeFastOK50 host163 tags163_4).trans (halfFastOK50 host163 tags163_4).symm).trans halfNumber163_50

theorem number163_Grams8 : (treeFast51 host163 tags163_4 + 0) = -53661516664697716364208291551155200 := by
  rw [add_zero]
  exact ((treeFastOK51 host163 tags163_4).trans (boostFastOK51 host163 tags163_4).symm).trans halfNumber163_51

theorem number163_Grams9 : (symFast53 host163 tags163_3 + 0) = 188770616070851506419674641874995200 := by
  rw [add_zero]
  exact ((symFastOK53 host163 tags163_3).trans (quadFastOK53 host163 computedSymm163 tags163_3 tagOK163_3).symm).trans halfNumber163_53

theorem number163_Grams10 : (symFast54 host163 tags163_3 + 0) = -395081365741851203117449262633779200 := by
  rw [add_zero]
  exact ((symFastOK54 host163 tags163_3).trans (quadFastOK54 host163 computedSymm163 tags163_3 tagOK163_3).symm).trans halfNumber163_54

end Erdos23Certificate90H8Core
