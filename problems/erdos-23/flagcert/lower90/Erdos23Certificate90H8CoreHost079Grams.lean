import Erdos23Certificate90H8CoreHost079GramsMixedPure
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

private theorem computedSymm79 : Symmetric host79 := by
  have eq : host79 = Erdos23Enumeration.matrix 8 3678483 := Erdos23Certificate90H8.padded_eq 3678483 padding79 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number79_Grams0 : (treeFast38 host79 tags79_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host79 tags79_4).trans (halfFastOK38 host79 tags79_4).symm).trans halfNumber79_38

theorem number79_Grams1 : (treeFast41 host79 tags79_4 + 0) = -255599958613660172383219520223744000 := by
  rw [add_zero]
  exact ((treeFastOK41 host79 tags79_4).trans (halfFastOK41 host79 tags79_4).symm).trans halfNumber79_41

theorem number79_Grams2 : (symFast44 host79 tags79_2 + 0) = -96045019857737092520748529444454400 := by
  rw [add_zero]
  exact ((symFastOK44 host79 tags79_2).trans (quadFastOK44 host79 computedSymm79 tags79_2 tagOK79_2).symm).trans halfNumber79_44

theorem number79_Grams3 : (treeFast46 host79 tags79_4 + 0) = -889198775114525675539868628123402240 := by
  rw [add_zero]
  exact ((treeFastOK46 host79 tags79_4).trans (halfFastOK46 host79 tags79_4).symm).trans halfNumber79_46

theorem number79_Grams4 : (treeFast47 host79 tags79_4 + 0) = 92253891634645781111107405312204800 := by
  rw [add_zero]
  exact ((treeFastOK47 host79 tags79_4).trans (halfFastOK47 host79 tags79_4).symm).trans halfNumber79_47

theorem number79_Grams5 : (symFast48 host79 tags79_3 + 0) = -136126515742119042826574315466547200 := by
  rw [add_zero]
  exact ((symFastOK48 host79 tags79_3).trans (quadFastOK48 host79 computedSymm79 tags79_3 tagOK79_3).symm).trans halfNumber79_48

theorem number79_Grams6 : (treeFast49 host79 tags79_4 + 0) = -968388895000263778406264112671969280 := by
  rw [add_zero]
  exact ((treeFastOK49 host79 tags79_4).trans (halfFastOK49 host79 tags79_4).symm).trans halfNumber79_49

theorem number79_Grams7 : (treeFast50 host79 tags79_4 + 0) = 462210266207691156891078048051118080 := by
  rw [add_zero]
  exact ((treeFastOK50 host79 tags79_4).trans (halfFastOK50 host79 tags79_4).symm).trans halfNumber79_50

theorem number79_Grams8 : (treeFast51 host79 tags79_4 + 0) = -20572668515112145587859412176849920 := by
  rw [add_zero]
  exact ((treeFastOK51 host79 tags79_4).trans (halfFastOK51 host79 tags79_4).symm).trans halfNumber79_51

theorem number79_Grams9 : (symFast53 host79 tags79_3 + 0) = 102056327666185075677557064384768000 := by
  rw [add_zero]
  exact ((symFastOK53 host79 tags79_3).trans (quadFastOK53 host79 computedSymm79 tags79_3 tagOK79_3).symm).trans halfNumber79_53

theorem number79_Grams10 : (symFast54 host79 tags79_3 + 0) = 223127464830803948519575826684313600 := by
  rw [add_zero]
  exact ((symFastOK54 host79 tags79_3).trans (quadFastOK54 host79 computedSymm79 tags79_3 tagOK79_3).symm).trans halfNumber79_54

end Erdos23Certificate90H8Core
