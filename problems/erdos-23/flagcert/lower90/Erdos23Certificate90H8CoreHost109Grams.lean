import Erdos23Certificate90H8CoreHost109GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm109 : Symmetric host109 := by
  have eq : host109 = Erdos23Enumeration.matrix 8 134635795 := Erdos23Certificate90H8.padded_eq 134635795 padding109 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number109_Grams0 : (treeFast38 host109 tags109_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host109 tags109_4).trans (boostFastOK38 host109 tags109_4).symm).trans halfNumber109_38

theorem number109_Grams1 : (treeFast41 host109 tags109_4 + 0) = -23653737738378133132300246721064960 := by
  rw [add_zero]
  exact ((treeFastOK41 host109 tags109_4).trans (boostFastOK41 host109 tags109_4).symm).trans halfNumber109_41

theorem number109_Grams2 : (symFast44 host109 tags109_2 + 0) = -10902578395451857814113821543628800 := by
  rw [add_zero]
  exact ((symFastOK44 host109 tags109_2).trans (quadFastOK44 host109 computedSymm109 tags109_2 tagOK109_2).symm).trans halfNumber109_44

theorem number109_Grams3 : (treeFast46 host109 tags109_4 + 0) = 652361931602826545628938346709893120 := by
  rw [add_zero]
  exact ((treeFastOK46 host109 tags109_4).trans (halfFastOK46 host109 tags109_4).symm).trans halfNumber109_46

theorem number109_Grams4 : (treeFast47 host109 tags109_4 + 0) = 21535824390823758605955473578229760 := by
  rw [add_zero]
  exact ((treeFastOK47 host109 tags109_4).trans (boostFastOK47 host109 tags109_4).symm).trans halfNumber109_47

theorem number109_Grams5 : (symFast48 host109 tags109_3 + 0) = 25272631480163686476574285152460800 := by
  rw [add_zero]
  exact ((symFastOK48 host109 tags109_3).trans (quadFastOK48 host109 computedSymm109 tags109_3 tagOK109_3).symm).trans halfNumber109_48

theorem number109_Grams6 : (treeFast49 host109 tags109_4 + 0) = 1067857612255522654283714751616942080 := by
  rw [add_zero]
  exact ((treeFastOK49 host109 tags109_4).trans (boostFastOK49 host109 tags109_4).symm).trans halfNumber109_49

theorem number109_Grams7 : (treeFast50 host109 tags109_4 + 0) = 53706014983794063796741715398041600 := by
  rw [add_zero]
  exact ((treeFastOK50 host109 tags109_4).trans (halfFastOK50 host109 tags109_4).symm).trans halfNumber109_50

theorem number109_Grams8 : (treeFast51 host109 tags109_4 + 0) = -12504280320125680077767198405283840 := by
  rw [add_zero]
  exact ((treeFastOK51 host109 tags109_4).trans (boostFastOK51 host109 tags109_4).symm).trans halfNumber109_51

theorem number109_Grams9 : (symFast53 host109 tags109_3 + 0) = 67819681457417589628712838688972800 := by
  rw [add_zero]
  exact ((symFastOK53 host109 tags109_3).trans (quadFastOK53 host109 computedSymm109 tags109_3 tagOK109_3).symm).trans halfNumber109_53

theorem number109_Grams10 : (symFast54 host109 tags109_3 + 0) = 139309868695451845481925502471372800 := by
  rw [add_zero]
  exact ((symFastOK54 host109 tags109_3).trans (quadFastOK54 host109 computedSymm109 tags109_3 tagOK109_3).symm).trans halfNumber109_54

end Erdos23Certificate90H8Core
