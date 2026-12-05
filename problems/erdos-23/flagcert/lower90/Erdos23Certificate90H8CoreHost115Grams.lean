import Erdos23Certificate90H8CoreHost115GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm115 : Symmetric host115 := by
  have eq : host115 = Erdos23Enumeration.matrix 8 1811 := Erdos23Certificate90H8.padded_eq 1811 padding115 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number115_Grams0 : (treeFast38 host115 tags115_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host115 tags115_4).trans (boostFastOK38 host115 tags115_4).symm).trans halfNumber115_38

theorem number115_Grams1 : (treeFast41 host115 tags115_4 + 0) = 335102272775979798595445123563653120 := by
  rw [add_zero]
  exact ((treeFastOK41 host115 tags115_4).trans (boostFastOK41 host115 tags115_4).symm).trans halfNumber115_41

theorem number115_Grams2 : (symFast44 host115 tags115_2 + 0) = -49930709756861499506157237814886400 := by
  rw [add_zero]
  exact ((symFastOK44 host115 tags115_2).trans (quadFastOK44 host115 computedSymm115 tags115_2 tagOK115_2).symm).trans halfNumber115_44

theorem number115_Grams3 : (treeFast46 host115 tags115_4 + 0) = -1009114806903125517401316438978846720 := by
  rw [add_zero]
  exact ((treeFastOK46 host115 tags115_4).trans (halfFastOK46 host115 tags115_4).symm).trans halfNumber115_46

theorem number115_Grams4 : (treeFast47 host115 tags115_4 + 0) = 136126524945874235363490822766018560 := by
  rw [add_zero]
  exact ((treeFastOK47 host115 tags115_4).trans (boostFastOK47 host115 tags115_4).symm).trans halfNumber115_47

theorem number115_Grams5 : (symFast48 host115 tags115_3 + 0) = -142698325644549345683469339909734400 := by
  rw [add_zero]
  exact ((symFastOK48 host115 tags115_3).trans (quadFastOK48 host115 computedSymm115 tags115_3 tagOK115_3).symm).trans halfNumber115_48

theorem number115_Grams6 : (treeFast49 host115 tags115_4 + 0) = 2451030160170980274822993420256481280 := by
  rw [add_zero]
  exact ((treeFastOK49 host115 tags115_4).trans (boostFastOK49 host115 tags115_4).symm).trans halfNumber115_49

theorem number115_Grams7 : (treeFast50 host115 tags115_4 + 0) = -325551180500841778611072753664880640 := by
  rw [add_zero]
  exact ((treeFastOK50 host115 tags115_4).trans (halfFastOK50 host115 tags115_4).symm).trans halfNumber115_50

theorem number115_Grams8 : (treeFast51 host115 tags115_4 + 0) = -114218115588592827176758798539509760 := by
  rw [add_zero]
  exact ((treeFastOK51 host115 tags115_4).trans (boostFastOK51 host115 tags115_4).symm).trans halfNumber115_51

theorem number115_Grams9 : (symFast53 host115 tags115_3 + 0) = 59917260976723518747425806069094400 := by
  rw [add_zero]
  exact ((symFastOK53 host115 tags115_3).trans (quadFastOK53 host115 computedSymm115 tags115_3 tagOK115_3).symm).trans halfNumber115_53

theorem number115_Grams10 : (symFast54 host115 tags115_3 + 0) = 214645176575413454712287657543270400 := by
  rw [add_zero]
  exact ((symFastOK54 host115 tags115_3).trans (quadFastOK54 host115 computedSymm115 tags115_3 tagOK115_3).symm).trans halfNumber115_54

end Erdos23Certificate90H8Core
