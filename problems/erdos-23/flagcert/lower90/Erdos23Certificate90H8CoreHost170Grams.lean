import Erdos23Certificate90H8CoreHost170GramsMixedPure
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

private theorem computedSymm170 : Symmetric host170 := by
  have eq : host170 = Erdos23Enumeration.matrix 8 134486803 := Erdos23Certificate90H8.padded_eq 134486803 padding170 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number170_Grams0 : (treeFast38 host170 tags170_4 + 0) = -81422512436345354356599266728366080 := by
  rw [add_zero]
  exact ((treeFastOK38 host170 tags170_4).trans (halfFastOK38 host170 tags170_4).symm).trans halfNumber170_38

theorem number170_Grams1 : (treeFast41 host170 tags170_4 + 0) = 525060436071321344699799806906634240 := by
  rw [add_zero]
  exact ((treeFastOK41 host170 tags170_4).trans (halfFastOK41 host170 tags170_4).symm).trans halfNumber170_41

theorem number170_Grams2 : (symFast44 host170 tags170_2 + 0) = -7982404294310355961641262443724800 := by
  rw [add_zero]
  exact ((symFastOK44 host170 tags170_2).trans (quadFastOK44 host170 computedSymm170 tags170_2 tagOK170_2).symm).trans halfNumber170_44

theorem number170_Grams3 : (treeFast46 host170 tags170_4 + 0) = -56996842131117303680972046914703360 := by
  rw [add_zero]
  exact ((treeFastOK46 host170 tags170_4).trans (halfFastOK46 host170 tags170_4).symm).trans halfNumber170_46

theorem number170_Grams4 : (treeFast47 host170 tags170_4 + 0) = -176027496502128342355118966132305920 := by
  rw [add_zero]
  exact ((treeFastOK47 host170 tags170_4).trans (halfFastOK47 host170 tags170_4).symm).trans halfNumber170_47

theorem number170_Grams5 : (symFast48 host170 tags170_3 + 0) = 41465258604674454626851541898700800 := by
  rw [add_zero]
  exact ((symFastOK48 host170 tags170_3).trans (quadFastOK48 host170 computedSymm170 tags170_3 tagOK170_3).symm).trans halfNumber170_48

theorem number170_Grams6 : (treeFast49 host170 tags170_4 + 0) = 238626452341674522754628325442744320 := by
  rw [add_zero]
  exact ((treeFastOK49 host170 tags170_4).trans (halfFastOK49 host170 tags170_4).symm).trans halfNumber170_49

theorem number170_Grams7 : (treeFast50 host170 tags170_4 + 0) = 323313427602626691474724350760243200 := by
  rw [add_zero]
  exact ((treeFastOK50 host170 tags170_4).trans (halfFastOK50 host170 tags170_4).symm).trans halfNumber170_50

theorem number170_Grams8 : (treeFast51 host170 tags170_4 + 0) = -24445713258378789026026308987095040 := by
  rw [add_zero]
  exact ((treeFastOK51 host170 tags170_4).trans (halfFastOK51 host170 tags170_4).symm).trans halfNumber170_51

theorem number170_Grams9 : (symFast53 host170 tags170_3 + 0) = 134676135524398056353117948131891200 := by
  rw [add_zero]
  exact ((symFastOK53 host170 tags170_3).trans (quadFastOK53 host170 computedSymm170 tags170_3 tagOK170_3).symm).trans halfNumber170_53

theorem number170_Grams10 : (symFast54 host170 tags170_3 + 0) = 97444843288823878372974855271219200 := by
  rw [add_zero]
  exact ((symFastOK54 host170 tags170_3).trans (quadFastOK54 host170 computedSymm170 tags170_3 tagOK170_3).symm).trans halfNumber170_54

end Erdos23Certificate90H8Core
