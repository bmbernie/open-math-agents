import Erdos23Certificate90H8CoreHost081GramsMixedPure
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

private theorem computedSymm81 : Symmetric host81 := by
  have eq : host81 = Erdos23Enumeration.matrix 8 26747155 := Erdos23Certificate90H8.padded_eq 26747155 padding81 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number81_Grams0 : (treeFast38 host81 tags81_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host81 tags81_4).trans (halfFastOK38 host81 tags81_4).symm).trans halfNumber81_38

theorem number81_Grams1 : (treeFast41 host81 tags81_4 + 0) = -280580174839803860060145221087723520 := by
  rw [add_zero]
  exact ((treeFastOK41 host81 tags81_4).trans (halfFastOK41 host81 tags81_4).symm).trans halfNumber81_41

theorem number81_Grams2 : (symFast44 host81 tags81_2 + 0) = -92958148351959564474385696884326400 := by
  rw [add_zero]
  exact ((symFastOK44 host81 tags81_2).trans (quadFastOK44 host81 computedSymm81 tags81_2 tagOK81_2).symm).trans halfNumber81_44

theorem number81_Grams3 : (treeFast46 host81 tags81_4 + 0) = -701544104247883261615844975264378880 := by
  rw [add_zero]
  exact ((treeFastOK46 host81 tags81_4).trans (halfFastOK46 host81 tags81_4).symm).trans halfNumber81_46

theorem number81_Grams4 : (treeFast47 host81 tags81_4 + 0) = -42566237336728947528508342418472960 := by
  rw [add_zero]
  exact ((treeFastOK47 host81 tags81_4).trans (halfFastOK47 host81 tags81_4).symm).trans halfNumber81_47

theorem number81_Grams5 : (symFast48 host81 tags81_3 + 0) = -84164367510354030867423034667827200 := by
  rw [add_zero]
  exact ((symFastOK48 host81 tags81_3).trans (quadFastOK48 host81 computedSymm81 tags81_3 tagOK81_3).symm).trans halfNumber81_48

theorem number81_Grams6 : (treeFast49 host81 tags81_4 + 0) = -712945278393375722739625799810887680 := by
  rw [add_zero]
  exact ((treeFastOK49 host81 tags81_4).trans (halfFastOK49 host81 tags81_4).symm).trans halfNumber81_49

theorem number81_Grams7 : (treeFast50 host81 tags81_4 + 0) = -592817515761488174453945717210419200 := by
  rw [add_zero]
  exact ((treeFastOK50 host81 tags81_4).trans (halfFastOK50 host81 tags81_4).symm).trans halfNumber81_50

theorem number81_Grams8 : (treeFast51 host81 tags81_4 + 0) = 66536582426927586232984118128035840 := by
  rw [add_zero]
  exact ((treeFastOK51 host81 tags81_4).trans (halfFastOK51 host81 tags81_4).symm).trans halfNumber81_51

theorem number81_Grams9 : (symFast53 host81 tags81_3 + 0) = 102568048688724161839618909218508800 := by
  rw [add_zero]
  exact ((symFastOK53 host81 tags81_3).trans (quadFastOK53 host81 computedSymm81 tags81_3 tagOK81_3).symm).trans halfNumber81_53

theorem number81_Grams10 : (symFast54 host81 tags81_3 + 0) = 169010582164160073373867445379072000 := by
  rw [add_zero]
  exact ((symFastOK54 host81 tags81_3).trans (quadFastOK54 host81 computedSymm81 tags81_3 tagOK81_3).symm).trans halfNumber81_54

end Erdos23Certificate90H8Core
