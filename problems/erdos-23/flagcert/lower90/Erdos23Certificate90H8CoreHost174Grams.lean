import Erdos23Certificate90H8CoreHost174GramsMixedPure0
import Erdos23Certificate90H8CoreHost174GramsMixedPure1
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

private theorem computedSymm174 : Symmetric host174 := by
  have eq : host174 = Erdos23Enumeration.matrix 8 25467667 := Erdos23Certificate90H8.padded_eq 25467667 padding174 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number174_Grams0 : (treeFast38 host174 tags174_4 + 0) = 628670948255684875835381099916288000 := by
  rw [add_zero]
  exact ((treeFastOK38 host174 tags174_4).trans (halfFastOK38 host174 tags174_4).symm).trans halfNumber174_38

theorem number174_Grams1 : (treeFast41 host174 tags174_4 + 0) = -344738414474356941919641292810629120 := by
  rw [add_zero]
  exact ((treeFastOK41 host174 tags174_4).trans (halfFastOK41 host174 tags174_4).symm).trans halfNumber174_41

theorem number174_Grams2 : (symFast44 host174 tags174_2 + 0) = 136076798990693260410714036633600 := by
  rw [add_zero]
  exact ((symFastOK44 host174 tags174_2).trans (quadFastOK44 host174 computedSymm174 tags174_2 tagOK174_2).symm).trans halfNumber174_44

theorem number174_Grams3 : (treeFast46 host174 tags174_4 + 0) = 970854042619198347997394631740497920 := by
  rw [add_zero]
  exact ((treeFastOK46 host174 tags174_4).trans (halfFastOK46 host174 tags174_4).symm).trans halfNumber174_46

theorem number174_Grams4 : (treeFast47 host174 tags174_4 + 0) = 239873062601386563932022821939712000 := by
  rw [add_zero]
  exact ((treeFastOK47 host174 tags174_4).trans (halfFastOK47 host174 tags174_4).symm).trans halfNumber174_47

theorem number174_Grams5 : (symFast48 host174 tags174_3 + 0) = -98348219870775236722835774201548800 := by
  rw [add_zero]
  exact ((symFastOK48 host174 tags174_3).trans (quadFastOK48 host174 computedSymm174 tags174_3 tagOK174_3).symm).trans halfNumber174_48

theorem number174_Grams6 : (treeFast49 host174 tags174_4 + 0) = -1137912182514223701371496466804776960 := by
  rw [add_zero]
  exact ((treeFastOK49 host174 tags174_4).trans (halfFastOK49 host174 tags174_4).symm).trans halfNumber174_49

theorem number174_Grams7 : (treeFast50 host174 tags174_4 + 0) = 1501146419258779658337632711830732800 := by
  rw [add_zero]
  exact ((treeFastOK50 host174 tags174_4).trans (halfFastOK50 host174 tags174_4).symm).trans halfNumber174_50

theorem number174_Grams8 : (treeFast51 host174 tags174_4 + 0) = 150625480809122000683133805539328000 := by
  rw [add_zero]
  exact ((treeFastOK51 host174 tags174_4).trans (halfFastOK51 host174 tags174_4).symm).trans halfNumber174_51

theorem number174_Grams9 : (symFast53 host174 tags174_3 + 0) = 149159441596549392178691877683712000 := by
  rw [add_zero]
  exact ((symFastOK53 host174 tags174_3).trans (quadFastOK53 host174 computedSymm174 tags174_3 tagOK174_3).symm).trans halfNumber174_53

theorem number174_Grams10 : (symFast54 host174 tags174_3 + 0) = -136692787385854733135823290607206400 := by
  rw [add_zero]
  exact ((symFastOK54 host174 tags174_3).trans (quadFastOK54 host174 computedSymm174 tags174_3 tagOK174_3).symm).trans halfNumber174_54

end Erdos23Certificate90H8Core
