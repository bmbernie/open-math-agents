import Erdos23Certificate90H8CoreHost080GramsMixedPure
import Erdos23Certificate90H8CoreHalf38Proof
import Erdos23Certificate90H8CoreHalf41Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreHalf47Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreHalf49Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreHalf51Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8HostPadding

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core Erdos23Enumeration

private theorem computedSymm80 : Symmetric host80 := by
  have eq : host80 = Erdos23Enumeration.matrix 8 14164243 := Erdos23Certificate90H8.padded_eq 14164243 padding80 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number80_Grams0 : (treeFast38 host80 tags80_4 + 0) = -422699801907762756735867293834649600 := by
  rw [add_zero]
  exact ((treeFastOK38 host80 tags80_4).trans (halfFastOK38 host80 tags80_4).symm).trans halfNumber80_38

theorem number80_Grams1 : (treeFast41 host80 tags80_4 + 0) = -1273311026610570816006809487680962560 := by
  rw [add_zero]
  exact ((treeFastOK41 host80 tags80_4).trans (halfFastOK41 host80 tags80_4).symm).trans halfNumber80_41

theorem number80_Grams2 : (symFast44 host80 tags80_2 + 0) = -89594510157735064416630081198489600 := by
  rw [add_zero]
  exact ((symFastOK44 host80 tags80_2).trans (quadFastOK44 host80 computedSymm80 tags80_2 tagOK80_2).symm).trans halfNumber80_44

theorem number80_Grams3 : (treeFast46 host80 tags80_4 + 0) = -493555226401750671800596527591997440 := by
  rw [add_zero]
  exact ((treeFastOK46 host80 tags80_4).trans (halfFastOK46 host80 tags80_4).symm).trans halfNumber80_46

theorem number80_Grams4 : (treeFast47 host80 tags80_4 + 0) = -268586311313390046329704797384744960 := by
  rw [add_zero]
  exact ((treeFastOK47 host80 tags80_4).trans (halfFastOK47 host80 tags80_4).symm).trans halfNumber80_47

theorem number80_Grams5 : (symFast48 host80 tags80_3 + 0) = -150791504330815474583388864257740800 := by
  rw [add_zero]
  exact ((symFastOK48 host80 tags80_3).trans (quadFastOK48 host80 computedSymm80 tags80_3 tagOK80_3).symm).trans halfNumber80_48

theorem number80_Grams6 : (treeFast49 host80 tags80_4 + 0) = -573366226546263223301344112577208320 := by
  rw [add_zero]
  exact ((treeFastOK49 host80 tags80_4).trans (halfFastOK49 host80 tags80_4).symm).trans halfNumber80_49

theorem number80_Grams7 : (treeFast50 host80 tags80_4 + 0) = 1476161445403455334220550493980426240 := by
  rw [add_zero]
  exact ((treeFastOK50 host80 tags80_4).trans (halfFastOK50 host80 tags80_4).symm).trans halfNumber80_50

theorem number80_Grams8 : (treeFast51 host80 tags80_4 + 0) = 93579347472972594664228550612428800 := by
  rw [add_zero]
  exact ((treeFastOK51 host80 tags80_4).trans (halfFastOK51 host80 tags80_4).symm).trans halfNumber80_51

theorem number80_Grams9 : (symFast53 host80 tags80_3 + 0) = 249859344214710449452870345478246400 := by
  rw [add_zero]
  exact ((symFastOK53 host80 tags80_3).trans (quadFastOK53 host80 computedSymm80 tags80_3 tagOK80_3).symm).trans halfNumber80_53

theorem number80_Grams10 : (symFast54 host80 tags80_3 + 0) = 384633727997834091625155885544243200 := by
  rw [add_zero]
  exact ((symFastOK54 host80 tags80_3).trans (quadFastOK54 host80 computedSymm80 tags80_3 tagOK80_3).symm).trans halfNumber80_54

end Erdos23Certificate90H8Core
