import Erdos23Certificate90H8CoreHost237GramsMemoPureB38B41B47B49B510
import Erdos23Certificate90H8CoreHost237GramsMemoPureB38B41B47B49B511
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

private theorem computedSymm237 : Symmetric host237 := by
  have eq : host237 = Erdos23Enumeration.matrix 8 39322739 := Erdos23Certificate90H8.padded_eq 39322739 padding237 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number237_Grams0 : (treeFast38 host237 tags237_4 + 0) = -1582748305491059901455208048037601280 := by
  rw [add_zero]
  exact ((treeFastOK38 host237 tags237_4).trans (boostFastOK38 host237 tags237_4).symm).trans halfNumber237_38

theorem number237_Grams1 : (treeFast41 host237 tags237_4 + 0) = -690597038152664395393550207869992960 := by
  rw [add_zero]
  exact ((treeFastOK41 host237 tags237_4).trans (boostFastOK41 host237 tags237_4).symm).trans halfNumber237_41

theorem number237_Grams2 : (symFast44 host237 tags237_2 + 0) = -63534297092312087561053367569612800 := by
  rw [add_zero]
  exact ((symFastOK44 host237 tags237_2).trans (quadFastOK44 host237 computedSymm237 tags237_2 tagOK237_2).symm).trans halfNumber237_44

theorem number237_Grams3 : (treeFast46 host237 tags237_4 + 0) = 309083951644207848270744550292459520 := by
  rw [add_zero]
  exact ((treeFastOK46 host237 tags237_4).trans (halfFastOK46 host237 tags237_4).symm).trans halfNumber237_46

theorem number237_Grams4 : (treeFast47 host237 tags237_4 + 0) = 160138023317644304260188556897259520 := by
  rw [add_zero]
  exact ((treeFastOK47 host237 tags237_4).trans (boostFastOK47 host237 tags237_4).symm).trans halfNumber237_47

theorem number237_Grams5 : (symFast48 host237 tags237_3 + 0) = -133374114657969145736363471813529600 := by
  rw [add_zero]
  exact ((symFastOK48 host237 tags237_3).trans (quadFastOK48 host237 computedSymm237 tags237_3 tagOK237_3).symm).trans halfNumber237_48

theorem number237_Grams6 : (treeFast49 host237 tags237_4 + 0) = -339959138680968364568923966144143360 := by
  rw [add_zero]
  exact ((treeFastOK49 host237 tags237_4).trans (boostFastOK49 host237 tags237_4).symm).trans halfNumber237_49

theorem number237_Grams7 : (treeFast50 host237 tags237_4 + 0) = 157493152865943822082128129533583360 := by
  rw [add_zero]
  exact ((treeFastOK50 host237 tags237_4).trans (halfFastOK50 host237 tags237_4).symm).trans halfNumber237_50

theorem number237_Grams8 : (treeFast51 host237 tags237_4 + 0) = 60655475915500045497379089689994240 := by
  rw [add_zero]
  exact ((treeFastOK51 host237 tags237_4).trans (boostFastOK51 host237 tags237_4).symm).trans halfNumber237_51

theorem number237_Grams9 : (symFast53 host237 tags237_3 + 0) = 14566847782993450453378383265382400 := by
  rw [add_zero]
  exact ((symFastOK53 host237 tags237_3).trans (quadFastOK53 host237 computedSymm237 tags237_3 tagOK237_3).symm).trans halfNumber237_53

theorem number237_Grams10 : (symFast54 host237 tags237_3 + 0) = -178386432813741865866813356123750400 := by
  rw [add_zero]
  exact ((symFastOK54 host237 tags237_3).trans (quadFastOK54 host237 computedSymm237 tags237_3 tagOK237_3).symm).trans halfNumber237_54

end Erdos23Certificate90H8Core
