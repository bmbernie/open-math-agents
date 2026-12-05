import Erdos23Certificate90H8CoreHost074GramsMixedPure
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

private theorem computedSymm74 : Symmetric host74 := by
  have eq : host74 = Erdos23Enumeration.matrix 8 532755 := Erdos23Certificate90H8.padded_eq 532755 padding74 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number74_Grams0 : (treeFast38 host74 tags74_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host74 tags74_4).trans (halfFastOK38 host74 tags74_4).symm).trans halfNumber74_38

theorem number74_Grams1 : (treeFast41 host74 tags74_4 + 0) = 262774651612392155347523805155051520 := by
  rw [add_zero]
  exact ((treeFastOK41 host74 tags74_4).trans (halfFastOK41 host74 tags74_4).symm).trans halfNumber74_41

theorem number74_Grams2 : (symFast44 host74 tags74_2 + 0) = -83065170684405886876688882997657600 := by
  rw [add_zero]
  exact ((symFastOK44 host74 tags74_2).trans (quadFastOK44 host74 computedSymm74 tags74_2 tagOK74_2).symm).trans halfNumber74_44

theorem number74_Grams3 : (treeFast46 host74 tags74_4 + 0) = -1446079610497222817652811335334686720 := by
  rw [add_zero]
  exact ((treeFastOK46 host74 tags74_4).trans (halfFastOK46 host74 tags74_4).symm).trans halfNumber74_46

theorem number74_Grams4 : (treeFast47 host74 tags74_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK47 host74 tags74_4).trans (halfFastOK47 host74 tags74_4).symm).trans halfNumber74_47

theorem number74_Grams5 : (symFast48 host74 tags74_3 + 0) = -104931227731131700922225949626880000 := by
  rw [add_zero]
  exact ((symFastOK48 host74 tags74_3).trans (quadFastOK48 host74 computedSymm74 tags74_3 tagOK74_3).symm).trans halfNumber74_48

theorem number74_Grams6 : (treeFast49 host74 tags74_4 + 0) = -505695547901914517134445580212428800 := by
  rw [add_zero]
  exact ((treeFastOK49 host74 tags74_4).trans (halfFastOK49 host74 tags74_4).symm).trans halfNumber74_49

theorem number74_Grams7 : (treeFast50 host74 tags74_4 + 0) = 76897419047677808011843452064235520 := by
  rw [add_zero]
  exact ((treeFastOK50 host74 tags74_4).trans (halfFastOK50 host74 tags74_4).symm).trans halfNumber74_50

theorem number74_Grams8 : (treeFast51 host74 tags74_4 + 0) = -70388853691540499648889896938675200 := by
  rw [add_zero]
  exact ((treeFastOK51 host74 tags74_4).trans (halfFastOK51 host74 tags74_4).symm).trans halfNumber74_51

theorem number74_Grams9 : (symFast53 host74 tags74_3 + 0) = -6650087110570168329375860942131200 := by
  rw [add_zero]
  exact ((symFastOK53 host74 tags74_3).trans (quadFastOK53 host74 computedSymm74 tags74_3 tagOK74_3).symm).trans halfNumber74_53

theorem number74_Grams10 : (symFast54 host74 tags74_3 + 0) = 37896109665964966204379775339724800 := by
  rw [add_zero]
  exact ((symFastOK54 host74 tags74_3).trans (quadFastOK54 host74 computedSymm74 tags74_3 tagOK74_3).symm).trans halfNumber74_54

end Erdos23Certificate90H8Core
