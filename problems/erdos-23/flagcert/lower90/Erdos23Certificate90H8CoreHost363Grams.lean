import Erdos23Certificate90H8CoreHost363GramsMixedPure0
import Erdos23Certificate90H8CoreHost363GramsMixedPure1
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

private theorem computedSymm363 : Symmetric host363 := by
  have eq : host363 = Erdos23Enumeration.matrix 8 67642803 := Erdos23Certificate90H8.padded_eq 67642803 padding363 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number363_Grams0 : (treeFast38 host363 tags363_4 + 0) = -1973393117768520770569869719084359680 := by
  rw [add_zero]
  exact ((treeFastOK38 host363 tags363_4).trans (halfFastOK38 host363 tags363_4).symm).trans halfNumber363_38

theorem number363_Grams1 : (treeFast41 host363 tags363_4 + 0) = 1212948495461736803922471913499136000 := by
  rw [add_zero]
  exact ((treeFastOK41 host363 tags363_4).trans (halfFastOK41 host363 tags363_4).symm).trans halfNumber363_41

theorem number363_Grams2 : (symFast44 host363 tags363_2 + 0) = 142369035796638712794936081973248000 := by
  rw [add_zero]
  exact ((symFastOK44 host363 tags363_2).trans (quadFastOK44 host363 computedSymm363 tags363_2 tagOK363_2).symm).trans halfNumber363_44

theorem number363_Grams3 : (treeFast46 host363 tags363_4 + 0) = -374499947586474841165843102476779520 := by
  rw [add_zero]
  exact ((treeFastOK46 host363 tags363_4).trans (halfFastOK46 host363 tags363_4).symm).trans halfNumber363_46

theorem number363_Grams4 : (treeFast47 host363 tags363_4 + 0) = 112914264116074952898844854766878720 := by
  rw [add_zero]
  exact ((treeFastOK47 host363 tags363_4).trans (halfFastOK47 host363 tags363_4).symm).trans halfNumber363_47

theorem number363_Grams5 : (symFast48 host363 tags363_3 + 0) = 237100221190204807845157905849753600 := by
  rw [add_zero]
  exact ((symFastOK48 host363 tags363_3).trans (quadFastOK48 host363 computedSymm363 tags363_3 tagOK363_3).symm).trans halfNumber363_48

theorem number363_Grams6 : (treeFast49 host363 tags363_4 + 0) = 136722348851287128507704764560384000 := by
  rw [add_zero]
  exact ((treeFastOK49 host363 tags363_4).trans (halfFastOK49 host363 tags363_4).symm).trans halfNumber363_49

theorem number363_Grams7 : (treeFast50 host363 tags363_4 + 0) = -1908258992799143856814684570950696960 := by
  rw [add_zero]
  exact ((treeFastOK50 host363 tags363_4).trans (halfFastOK50 host363 tags363_4).symm).trans halfNumber363_50

theorem number363_Grams8 : (treeFast51 host363 tags363_4 + 0) = -292169315134551655524610458107289600 := by
  rw [add_zero]
  exact ((treeFastOK51 host363 tags363_4).trans (halfFastOK51 host363 tags363_4).symm).trans halfNumber363_51

theorem number363_Grams9 : (symFast53 host363 tags363_3 + 0) = -266583758678367747581666508729753600 := by
  rw [add_zero]
  exact ((symFastOK53 host363 tags363_3).trans (quadFastOK53 host363 computedSymm363 tags363_3 tagOK363_3).symm).trans halfNumber363_53

theorem number363_Grams10 : (symFast54 host363 tags363_3 + 0) = -106836652476253197142036435736985600 := by
  rw [add_zero]
  exact ((symFastOK54 host363 tags363_3).trans (quadFastOK54 host363 computedSymm363 tags363_3 tagOK363_3).symm).trans halfNumber363_54

end Erdos23Certificate90H8Core
