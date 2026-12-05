import Erdos23Certificate90H8CoreHost102GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm102 : Symmetric host102 := by
  have eq : host102 = Erdos23Enumeration.matrix 8 69427475 := Erdos23Certificate90H8.padded_eq 69427475 padding102 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number102_Grams0 : (treeFast38 host102 tags102_4 + 0) = -27875978822960392050047787155804160 := by
  rw [add_zero]
  exact ((treeFastOK38 host102 tags102_4).trans (boostFastOK38 host102 tags102_4).symm).trans halfNumber102_38

theorem number102_Grams1 : (treeFast41 host102 tags102_4 + 0) = 941423623976331547551904777133967360 := by
  rw [add_zero]
  exact ((treeFastOK41 host102 tags102_4).trans (boostFastOK41 host102 tags102_4).symm).trans halfNumber102_41

theorem number102_Grams2 : (symFast44 host102 tags102_2 + 0) = -8605971039102966441230815390924800 := by
  rw [add_zero]
  exact ((symFastOK44 host102 tags102_2).trans (quadFastOK44 host102 computedSymm102 tags102_2 tagOK102_2).symm).trans halfNumber102_44

theorem number102_Grams3 : (treeFast46 host102 tags102_4 + 0) = -335947098354652098045677080836771840 := by
  rw [add_zero]
  exact ((treeFastOK46 host102 tags102_4).trans (halfFastOK46 host102 tags102_4).symm).trans halfNumber102_46

theorem number102_Grams4 : (treeFast47 host102 tags102_4 + 0) = -283379865267229747034455072029757440 := by
  rw [add_zero]
  exact ((treeFastOK47 host102 tags102_4).trans (boostFastOK47 host102 tags102_4).symm).trans halfNumber102_47

theorem number102_Grams5 : (symFast48 host102 tags102_3 + 0) = 33849007686618983796884404372992000 := by
  rw [add_zero]
  exact ((symFastOK48 host102 tags102_3).trans (quadFastOK48 host102 computedSymm102 tags102_3 tagOK102_3).symm).trans halfNumber102_48

theorem number102_Grams6 : (treeFast49 host102 tags102_4 + 0) = -279744655356719865458146923608125440 := by
  rw [add_zero]
  exact ((treeFastOK49 host102 tags102_4).trans (boostFastOK49 host102 tags102_4).symm).trans halfNumber102_49

theorem number102_Grams7 : (treeFast50 host102 tags102_4 + 0) = 107717425196892754068171930268016640 := by
  rw [add_zero]
  exact ((treeFastOK50 host102 tags102_4).trans (halfFastOK50 host102 tags102_4).symm).trans halfNumber102_50

theorem number102_Grams8 : (treeFast51 host102 tags102_4 + 0) = 25922436602652091941099686348252160 := by
  rw [add_zero]
  exact ((treeFastOK51 host102 tags102_4).trans (boostFastOK51 host102 tags102_4).symm).trans halfNumber102_51

theorem number102_Grams9 : (symFast53 host102 tags102_3 + 0) = 115118718828564514288015442863411200 := by
  rw [add_zero]
  exact ((symFastOK53 host102 tags102_3).trans (quadFastOK53 host102 computedSymm102 tags102_3 tagOK102_3).symm).trans halfNumber102_53

theorem number102_Grams10 : (symFast54 host102 tags102_3 + 0) = 136520141801180585478311161449676800 := by
  rw [add_zero]
  exact ((symFastOK54 host102 tags102_3).trans (quadFastOK54 host102 computedSymm102 tags102_3 tagOK102_3).symm).trans halfNumber102_54

end Erdos23Certificate90H8Core
