import Erdos23Certificate90H8CoreHost083GramsMixedPure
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

private theorem computedSymm83 : Symmetric host83 := by
  have eq : host83 = Erdos23Enumeration.matrix 8 134242579 := Erdos23Certificate90H8.padded_eq 134242579 padding83 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number83_Grams0 : (treeFast38 host83 tags83_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host83 tags83_4).trans (halfFastOK38 host83 tags83_4).symm).trans halfNumber83_38

theorem number83_Grams1 : (treeFast41 host83 tags83_4 + 0) = 1174809161520488926520115276683427840 := by
  rw [add_zero]
  exact ((treeFastOK41 host83 tags83_4).trans (halfFastOK41 host83 tags83_4).symm).trans halfNumber83_41

theorem number83_Grams2 : (symFast44 host83 tags83_2 + 0) = -137534584346953391193612777750528000 := by
  rw [add_zero]
  exact ((symFastOK44 host83 tags83_2).trans (quadFastOK44 host83 computedSymm83 tags83_2 tagOK83_2).symm).trans halfNumber83_44

theorem number83_Grams3 : (treeFast46 host83 tags83_4 + 0) = 676981581640545742486111589718712320 := by
  rw [add_zero]
  exact ((treeFastOK46 host83 tags83_4).trans (halfFastOK46 host83 tags83_4).symm).trans halfNumber83_46

theorem number83_Grams4 : (treeFast47 host83 tags83_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK47 host83 tags83_4).trans (halfFastOK47 host83 tags83_4).symm).trans halfNumber83_47

theorem number83_Grams5 : (symFast48 host83 tags83_3 + 0) = -106191471060397646922027941014118400 := by
  rw [add_zero]
  exact ((symFastOK48 host83 tags83_3).trans (quadFastOK48 host83 computedSymm83 tags83_3 tagOK83_3).symm).trans halfNumber83_48

theorem number83_Grams6 : (treeFast49 host83 tags83_4 + 0) = 1080489036348683301431354008178442240 := by
  rw [add_zero]
  exact ((treeFastOK49 host83 tags83_4).trans (halfFastOK49 host83 tags83_4).symm).trans halfNumber83_49

theorem number83_Grams7 : (treeFast50 host83 tags83_4 + 0) = -2231373984592430127941974206499184640 := by
  rw [add_zero]
  exact ((treeFastOK50 host83 tags83_4).trans (halfFastOK50 host83 tags83_4).symm).trans halfNumber83_50

theorem number83_Grams8 : (treeFast51 host83 tags83_4 + 0) = -295403557119179697292971919490887680 := by
  rw [add_zero]
  exact ((treeFastOK51 host83 tags83_4).trans (halfFastOK51 host83 tags83_4).symm).trans halfNumber83_51

theorem number83_Grams9 : (symFast53 host83 tags83_3 + 0) = -32196548177988364989546626349158400 := by
  rw [add_zero]
  exact ((symFastOK53 host83 tags83_3).trans (quadFastOK53 host83 computedSymm83 tags83_3 tagOK83_3).symm).trans halfNumber83_53

theorem number83_Grams10 : (symFast54 host83 tags83_3 + 0) = -397375907604321519821118000188620800 := by
  rw [add_zero]
  exact ((symFastOK54 host83 tags83_3).trans (quadFastOK54 host83 computedSymm83 tags83_3 tagOK83_3).symm).trans halfNumber83_54

end Erdos23Certificate90H8Core
