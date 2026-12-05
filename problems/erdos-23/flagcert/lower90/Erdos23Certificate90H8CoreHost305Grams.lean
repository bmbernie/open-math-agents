import Erdos23Certificate90H8CoreHost305GramsMemoPure
import Erdos23Certificate90H8CoreHalf38Proof
import Erdos23Certificate90H8CoreHalf41Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreHalf47Proof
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

private theorem computedSymm305 : Symmetric host305 := by
  have eq : host305 = Erdos23Enumeration.matrix 8 8455603 := Erdos23Certificate90H8.padded_eq 8455603 padding305 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number305_Grams0 : (treeFast38 host305 tags305_4 + 0) = -151271404816447635090801064283658240 := by
  rw [add_zero]
  exact ((treeFastOK38 host305 tags305_4).trans (halfFastOK38 host305 tags305_4).symm).trans halfNumber305_38

theorem number305_Grams1 : (treeFast41 host305 tags305_4 + 0) = 206617582479995046853005035219558400 := by
  rw [add_zero]
  exact ((treeFastOK41 host305 tags305_4).trans (halfFastOK41 host305 tags305_4).symm).trans halfNumber305_41

theorem number305_Grams2 : (symFast44 host305 tags305_2 + 0) = 43851614396173918145072329782067200 := by
  rw [add_zero]
  exact ((symFastOK44 host305 tags305_2).trans (quadFastOK44 host305 computedSymm305 tags305_2 tagOK305_2).symm).trans halfNumber305_44

theorem number305_Grams3 : (treeFast46 host305 tags305_4 + 0) = 833766518157785441924447716295270400 := by
  rw [add_zero]
  exact ((treeFastOK46 host305 tags305_4).trans (halfFastOK46 host305 tags305_4).symm).trans halfNumber305_46

theorem number305_Grams4 : (treeFast47 host305 tags305_4 + 0) = 455346952775465209785794402079129600 := by
  rw [add_zero]
  exact ((treeFastOK47 host305 tags305_4).trans (halfFastOK47 host305 tags305_4).symm).trans halfNumber305_47

theorem number305_Grams5 : (symFast48 host305 tags305_3 + 0) = -35027902437909514573518176349081600 := by
  rw [add_zero]
  exact ((symFastOK48 host305 tags305_3).trans (quadFastOK48 host305 computedSymm305 tags305_3 tagOK305_3).symm).trans halfNumber305_48

theorem number305_Grams6 : (treeFast49 host305 tags305_4 + 0) = 661765115693104514006566359341445120 := by
  rw [add_zero]
  exact ((treeFastOK49 host305 tags305_4).trans (halfFastOK49 host305 tags305_4).symm).trans halfNumber305_49

theorem number305_Grams7 : (treeFast50 host305 tags305_4 + 0) = -1021333065777275288289903714665226240 := by
  rw [add_zero]
  exact ((treeFastOK50 host305 tags305_4).trans (halfFastOK50 host305 tags305_4).symm).trans halfNumber305_50

theorem number305_Grams8 : (treeFast51 host305 tags305_4 + 0) = 90995024694975707564569424384409600 := by
  rw [add_zero]
  exact ((treeFastOK51 host305 tags305_4).trans (boostFastOK51 host305 tags305_4).symm).trans halfNumber305_51

theorem number305_Grams9 : (symFast53 host305 tags305_3 + 0) = 24851053376520465441481190445312000 := by
  rw [add_zero]
  exact ((symFastOK53 host305 tags305_3).trans (quadFastOK53 host305 computedSymm305 tags305_3 tagOK305_3).symm).trans halfNumber305_53

theorem number305_Grams10 : (symFast54 host305 tags305_3 + 0) = -119841635388023623071518202681753600 := by
  rw [add_zero]
  exact ((symFastOK54 host305 tags305_3).trans (quadFastOK54 host305 computedSymm305 tags305_3 tagOK305_3).symm).trans halfNumber305_54

end Erdos23Certificate90H8Core
