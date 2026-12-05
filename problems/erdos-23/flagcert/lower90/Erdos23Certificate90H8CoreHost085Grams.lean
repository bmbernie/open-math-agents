import Erdos23Certificate90H8CoreHost085GramsMixedPure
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

private theorem computedSymm85 : Symmetric host85 := by
  have eq : host85 = Erdos23Enumeration.matrix 8 2154771 := Erdos23Certificate90H8.padded_eq 2154771 padding85 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number85_Grams0 : (treeFast38 host85 tags85_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host85 tags85_4).trans (halfFastOK38 host85 tags85_4).symm).trans halfNumber85_38

theorem number85_Grams1 : (treeFast41 host85 tags85_4 + 0) = -588676938204575648273669492463083520 := by
  rw [add_zero]
  exact ((treeFastOK41 host85 tags85_4).trans (halfFastOK41 host85 tags85_4).symm).trans halfNumber85_41

theorem number85_Grams2 : (symFast44 host85 tags85_2 + 0) = -89262378821191939191438374132121600 := by
  rw [add_zero]
  exact ((symFastOK44 host85 tags85_2).trans (quadFastOK44 host85 computedSymm85 tags85_2 tagOK85_2).symm).trans halfNumber85_44

theorem number85_Grams3 : (treeFast46 host85 tags85_4 + 0) = 1117699385201720138646493124029194240 := by
  rw [add_zero]
  exact ((treeFastOK46 host85 tags85_4).trans (halfFastOK46 host85 tags85_4).symm).trans halfNumber85_46

theorem number85_Grams4 : (treeFast47 host85 tags85_4 + 0) = -137141558244615304161538045357178880 := by
  rw [add_zero]
  exact ((treeFastOK47 host85 tags85_4).trans (halfFastOK47 host85 tags85_4).symm).trans halfNumber85_47

theorem number85_Grams5 : (symFast48 host85 tags85_3 + 0) = -12521464699534154083136758434508800 := by
  rw [add_zero]
  exact ((symFastOK48 host85 tags85_3).trans (quadFastOK48 host85 computedSymm85 tags85_3 tagOK85_3).symm).trans halfNumber85_48

theorem number85_Grams6 : (treeFast49 host85 tags85_4 + 0) = 639913422630148132054742076726190080 := by
  rw [add_zero]
  exact ((treeFastOK49 host85 tags85_4).trans (halfFastOK49 host85 tags85_4).symm).trans halfNumber85_49

theorem number85_Grams7 : (treeFast50 host85 tags85_4 + 0) = -70865154250117819904780440437104640 := by
  rw [add_zero]
  exact ((treeFastOK50 host85 tags85_4).trans (halfFastOK50 host85 tags85_4).symm).trans halfNumber85_50

theorem number85_Grams8 : (treeFast51 host85 tags85_4 + 0) = -247933195491956426702967921826406400 := by
  rw [add_zero]
  exact ((treeFastOK51 host85 tags85_4).trans (halfFastOK51 host85 tags85_4).symm).trans halfNumber85_51

theorem number85_Grams9 : (symFast53 host85 tags85_3 + 0) = -187096930845895917898945507631001600 := by
  rw [add_zero]
  exact ((symFastOK53 host85 tags85_3).trans (quadFastOK53 host85 computedSymm85 tags85_3 tagOK85_3).symm).trans halfNumber85_53

theorem number85_Grams10 : (symFast54 host85 tags85_3 + 0) = 68718101846356838809137269676441600 := by
  rw [add_zero]
  exact ((symFastOK54 host85 tags85_3).trans (quadFastOK54 host85 computedSymm85 tags85_3 tagOK85_3).symm).trans halfNumber85_54

end Erdos23Certificate90H8Core
