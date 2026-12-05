import Erdos23Certificate90H8CoreHost110GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm110 : Symmetric host110 := by
  have eq : host110 = Erdos23Enumeration.matrix 8 136732947 := Erdos23Certificate90H8.padded_eq 136732947 padding110 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number110_Grams0 : (treeFast38 host110 tags110_4 + 0) = -181933490854831830188795302127293440 := by
  rw [add_zero]
  exact ((treeFastOK38 host110 tags110_4).trans (boostFastOK38 host110 tags110_4).symm).trans halfNumber110_38

theorem number110_Grams1 : (treeFast41 host110 tags110_4 + 0) = 203316221111070466527993953773977600 := by
  rw [add_zero]
  exact ((treeFastOK41 host110 tags110_4).trans (boostFastOK41 host110 tags110_4).symm).trans halfNumber110_41

theorem number110_Grams2 : (symFast44 host110 tags110_2 + 0) = -12382060354880594722984101121228800 := by
  rw [add_zero]
  exact ((symFastOK44 host110 tags110_2).trans (quadFastOK44 host110 computedSymm110 tags110_2 tagOK110_2).symm).trans halfNumber110_44

theorem number110_Grams3 : (treeFast46 host110 tags110_4 + 0) = 39955304364867381254982768472965120 := by
  rw [add_zero]
  exact ((treeFastOK46 host110 tags110_4).trans (halfFastOK46 host110 tags110_4).symm).trans halfNumber110_46

theorem number110_Grams4 : (treeFast47 host110 tags110_4 + 0) = 145759532633434763714270630380922880 := by
  rw [add_zero]
  exact ((treeFastOK47 host110 tags110_4).trans (boostFastOK47 host110 tags110_4).symm).trans halfNumber110_47

theorem number110_Grams5 : (symFast48 host110 tags110_3 + 0) = 19465122461661465023821033105920000 := by
  rw [add_zero]
  exact ((symFastOK48 host110 tags110_3).trans (quadFastOK48 host110 computedSymm110 tags110_3 tagOK110_3).symm).trans halfNumber110_48

theorem number110_Grams6 : (treeFast49 host110 tags110_4 + 0) = 135288487731869516747300436377763840 := by
  rw [add_zero]
  exact ((treeFastOK49 host110 tags110_4).trans (boostFastOK49 host110 tags110_4).symm).trans halfNumber110_49

theorem number110_Grams7 : (treeFast50 host110 tags110_4 + 0) = -276284271611384957850596145691914240 := by
  rw [add_zero]
  exact ((treeFastOK50 host110 tags110_4).trans (halfFastOK50 host110 tags110_4).symm).trans halfNumber110_50

theorem number110_Grams8 : (treeFast51 host110 tags110_4 + 0) = -30852615515543871795492556946357760 := by
  rw [add_zero]
  exact ((treeFastOK51 host110 tags110_4).trans (boostFastOK51 host110 tags110_4).symm).trans halfNumber110_51

theorem number110_Grams9 : (symFast53 host110 tags110_3 + 0) = -17669422308376914480825868688486400 := by
  rw [add_zero]
  exact ((symFastOK53 host110 tags110_3).trans (quadFastOK53 host110 computedSymm110 tags110_3 tagOK110_3).symm).trans halfNumber110_53

theorem number110_Grams10 : (symFast54 host110 tags110_3 + 0) = 256685395663156076404808619162009600 := by
  rw [add_zero]
  exact ((symFastOK54 host110 tags110_3).trans (quadFastOK54 host110 computedSymm110 tags110_3 tagOK110_3).symm).trans halfNumber110_54

end Erdos23Certificate90H8Core
