import Erdos23Certificate90H8CoreHost361GramsMixedPure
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

private theorem computedSymm361 : Symmetric host361 := by
  have eq : host361 = Erdos23Enumeration.matrix 8 533939 := Erdos23Certificate90H8.padded_eq 533939 padding361 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number361_Grams0 : (treeFast38 host361 tags361_4 + 0) = -417373369360740358863004340614840320 := by
  rw [add_zero]
  exact ((treeFastOK38 host361 tags361_4).trans (halfFastOK38 host361 tags361_4).symm).trans halfNumber361_38

theorem number361_Grams1 : (treeFast41 host361 tags361_4 + 0) = -155304789826349218280798567199744000 := by
  rw [add_zero]
  exact ((treeFastOK41 host361 tags361_4).trans (halfFastOK41 host361 tags361_4).symm).trans halfNumber361_41

theorem number361_Grams2 : (symFast44 host361 tags361_2 + 0) = 87014723181293166493293398074982400 := by
  rw [add_zero]
  exact ((symFastOK44 host361 tags361_2).trans (quadFastOK44 host361 computedSymm361 tags361_2 tagOK361_2).symm).trans halfNumber361_44

theorem number361_Grams3 : (treeFast46 host361 tags361_4 + 0) = -158394061036838768280469928957399040 := by
  rw [add_zero]
  exact ((treeFastOK46 host361 tags361_4).trans (halfFastOK46 host361 tags361_4).symm).trans halfNumber361_46

theorem number361_Grams4 : (treeFast47 host361 tags361_4 + 0) = 164767067320219950575118818696663040 := by
  rw [add_zero]
  exact ((treeFastOK47 host361 tags361_4).trans (halfFastOK47 host361 tags361_4).symm).trans halfNumber361_47

theorem number361_Grams5 : (symFast48 host361 tags361_3 + 0) = 186443982633351740436126252486144000 := by
  rw [add_zero]
  exact ((symFastOK48 host361 tags361_3).trans (quadFastOK48 host361 computedSymm361 tags361_3 tagOK361_3).symm).trans halfNumber361_48

theorem number361_Grams6 : (treeFast49 host361 tags361_4 + 0) = 718054785937814143555006425581690880 := by
  rw [add_zero]
  exact ((treeFastOK49 host361 tags361_4).trans (halfFastOK49 host361 tags361_4).symm).trans halfNumber361_49

theorem number361_Grams7 : (treeFast50 host361 tags361_4 + 0) = -399156212143106759254178594761850880 := by
  rw [add_zero]
  exact ((treeFastOK50 host361 tags361_4).trans (halfFastOK50 host361 tags361_4).symm).trans halfNumber361_50

theorem number361_Grams8 : (treeFast51 host361 tags361_4 + 0) = 243277590727845566908411552576358400 := by
  rw [add_zero]
  exact ((treeFastOK51 host361 tags361_4).trans (halfFastOK51 host361 tags361_4).symm).trans halfNumber361_51

theorem number361_Grams9 : (symFast53 host361 tags361_3 + 0) = -152850700649125822762481521074739200 := by
  rw [add_zero]
  exact ((symFastOK53 host361 tags361_3).trans (quadFastOK53 host361 computedSymm361 tags361_3 tagOK361_3).symm).trans halfNumber361_53

theorem number361_Grams10 : (symFast54 host361 tags361_3 + 0) = 456907028592301088816380080114892800 := by
  rw [add_zero]
  exact ((symFastOK54 host361 tags361_3).trans (quadFastOK54 host361 computedSymm361 tags361_3 tagOK361_3).symm).trans halfNumber361_54

end Erdos23Certificate90H8Core
