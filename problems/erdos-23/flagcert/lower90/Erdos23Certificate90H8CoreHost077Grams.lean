import Erdos23Certificate90H8CoreHost077GramsMixedPure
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

private theorem computedSymm77 : Symmetric host77 := by
  have eq : host77 = Erdos23Enumeration.matrix 8 201867315 := Erdos23Certificate90H8.padded_eq 201867315 padding77 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number77_Grams0 : (treeFast38 host77 tags77_4 + 0) = 1432042699909070605418017010734694400 := by
  rw [add_zero]
  exact ((treeFastOK38 host77 tags77_4).trans (halfFastOK38 host77 tags77_4).symm).trans halfNumber77_38

theorem number77_Grams1 : (treeFast41 host77 tags77_4 + 0) = -4043135618589248007775985096341585920 := by
  rw [add_zero]
  exact ((treeFastOK41 host77 tags77_4).trans (halfFastOK41 host77 tags77_4).symm).trans halfNumber77_41

theorem number77_Grams2 : (symFast44 host77 tags77_2 + 0) = -167807946634908396463624711097548800 := by
  rw [add_zero]
  exact ((symFastOK44 host77 tags77_2).trans (quadFastOK44 host77 computedSymm77 tags77_2 tagOK77_2).symm).trans halfNumber77_44

theorem number77_Grams3 : (treeFast46 host77 tags77_4 + 0) = 1040869284404256050011117440128778240 := by
  rw [add_zero]
  exact ((treeFastOK46 host77 tags77_4).trans (halfFastOK46 host77 tags77_4).symm).trans halfNumber77_46

theorem number77_Grams4 : (treeFast47 host77 tags77_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK47 host77 tags77_4).trans (halfFastOK47 host77 tags77_4).symm).trans halfNumber77_47

theorem number77_Grams5 : (symFast48 host77 tags77_3 + 0) = 0 := by
  rw [add_zero]
  exact ((symFastOK48 host77 tags77_3).trans (quadFastOK48 host77 computedSymm77 tags77_3 tagOK77_3).symm).trans halfNumber77_48

theorem number77_Grams6 : (treeFast49 host77 tags77_4 + 0) = -19435986005072004608953073078108160 := by
  rw [add_zero]
  exact ((treeFastOK49 host77 tags77_4).trans (halfFastOK49 host77 tags77_4).symm).trans halfNumber77_49

theorem number77_Grams7 : (treeFast50 host77 tags77_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK50 host77 tags77_4).trans (halfFastOK50 host77 tags77_4).symm).trans halfNumber77_50

theorem number77_Grams8 : (treeFast51 host77 tags77_4 + 0) = 23417227516223082015105171180748800 := by
  rw [add_zero]
  exact ((treeFastOK51 host77 tags77_4).trans (halfFastOK51 host77 tags77_4).symm).trans halfNumber77_51

theorem number77_Grams9 : (symFast53 host77 tags77_3 + 0) = 234963330830263621210655630831616000 := by
  rw [add_zero]
  exact ((symFastOK53 host77 tags77_3).trans (quadFastOK53 host77 computedSymm77 tags77_3 tagOK77_3).symm).trans halfNumber77_53

theorem number77_Grams10 : (symFast54 host77 tags77_3 + 0) = 361085615383225793962936291452518400 := by
  rw [add_zero]
  exact ((symFastOK54 host77 tags77_3).trans (quadFastOK54 host77 computedSymm77 tags77_3 tagOK77_3).symm).trans halfNumber77_54

end Erdos23Certificate90H8Core
