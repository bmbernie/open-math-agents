import Erdos23Certificate90H8CoreHost246GramsMemoPure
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

private theorem computedSymm246 : Symmetric host246 := by
  have eq : host246 = Erdos23Enumeration.matrix 8 134744179 := Erdos23Certificate90H8.padded_eq 134744179 padding246 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number246_Grams0 : (treeFast38 host246 tags246_4 + 0) = -55710515478362013961515067021747200 := by
  rw [add_zero]
  exact ((treeFastOK38 host246 tags246_4).trans (halfFastOK38 host246 tags246_4).symm).trans halfNumber246_38

theorem number246_Grams1 : (treeFast41 host246 tags246_4 + 0) = 391436706746701530557185602871848960 := by
  rw [add_zero]
  exact ((treeFastOK41 host246 tags246_4).trans (halfFastOK41 host246 tags246_4).symm).trans halfNumber246_41

theorem number246_Grams2 : (symFast44 host246 tags246_2 + 0) = -11767580965059213744600117682176000 := by
  rw [add_zero]
  exact ((symFastOK44 host246 tags246_2).trans (quadFastOK44 host246 computedSymm246 tags246_2 tagOK246_2).symm).trans halfNumber246_44

theorem number246_Grams3 : (treeFast46 host246 tags246_4 + 0) = 314270670878210686476491777396736000 := by
  rw [add_zero]
  exact ((treeFastOK46 host246 tags246_4).trans (halfFastOK46 host246 tags246_4).symm).trans halfNumber246_46

theorem number246_Grams4 : (treeFast47 host246 tags246_4 + 0) = 175963408914556961367750025911060480 := by
  rw [add_zero]
  exact ((treeFastOK47 host246 tags246_4).trans (halfFastOK47 host246 tags246_4).symm).trans halfNumber246_47

theorem number246_Grams5 : (symFast48 host246 tags246_3 + 0) = 10248334231417010543783663025408000 := by
  rw [add_zero]
  exact ((symFastOK48 host246 tags246_3).trans (quadFastOK48 host246 computedSymm246 tags246_3 tagOK246_3).symm).trans halfNumber246_48

theorem number246_Grams6 : (treeFast49 host246 tags246_4 + 0) = 462356278870744945671781429167575040 := by
  rw [add_zero]
  exact ((treeFastOK49 host246 tags246_4).trans (halfFastOK49 host246 tags246_4).symm).trans halfNumber246_49

theorem number246_Grams7 : (treeFast50 host246 tags246_4 + 0) = -170188196043988057637803071553228800 := by
  rw [add_zero]
  exact ((treeFastOK50 host246 tags246_4).trans (halfFastOK50 host246 tags246_4).symm).trans halfNumber246_50

theorem number246_Grams8 : (treeFast51 host246 tags246_4 + 0) = -40706455748466216038416716865804800 := by
  rw [add_zero]
  exact ((treeFastOK51 host246 tags246_4).trans (boostFastOK51 host246 tags246_4).symm).trans halfNumber246_51

theorem number246_Grams9 : (symFast53 host246 tags246_3 + 0) = 34819073852777679404157929841715200 := by
  rw [add_zero]
  exact ((symFastOK53 host246 tags246_3).trans (quadFastOK53 host246 computedSymm246 tags246_3 tagOK246_3).symm).trans halfNumber246_53

theorem number246_Grams10 : (symFast54 host246 tags246_3 + 0) = 6592619405274327629181834471014400 := by
  rw [add_zero]
  exact ((symFastOK54 host246 tags246_3).trans (quadFastOK54 host246 computedSymm246 tags246_3 tagOK246_3).symm).trans halfNumber246_54

end Erdos23Certificate90H8Core
