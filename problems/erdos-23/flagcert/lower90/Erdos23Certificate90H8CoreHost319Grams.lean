import Erdos23Certificate90H8CoreHost319GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm319 : Symmetric host319 := by
  have eq : host319 = Erdos23Enumeration.matrix 8 67176883 := Erdos23Certificate90H8.padded_eq 67176883 padding319 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number319_Grams0 : (treeFast38 host319 tags319_4 + 0) = -121451949129549934186604836370749440 := by
  rw [add_zero]
  exact ((treeFastOK38 host319 tags319_4).trans (boostFastOK38 host319 tags319_4).symm).trans halfNumber319_38

theorem number319_Grams1 : (treeFast41 host319 tags319_4 + 0) = 627872892135146083775227544943298560 := by
  rw [add_zero]
  exact ((treeFastOK41 host319 tags319_4).trans (boostFastOK41 host319 tags319_4).symm).trans halfNumber319_41

theorem number319_Grams2 : (symFast44 host319 tags319_2 + 0) = -45062824882381973690296411850342400 := by
  rw [add_zero]
  exact ((symFastOK44 host319 tags319_2).trans (quadFastOK44 host319 computedSymm319 tags319_2 tagOK319_2).symm).trans halfNumber319_44

theorem number319_Grams3 : (treeFast46 host319 tags319_4 + 0) = 458280361508287823374322865972510720 := by
  rw [add_zero]
  exact ((treeFastOK46 host319 tags319_4).trans (halfFastOK46 host319 tags319_4).symm).trans halfNumber319_46

theorem number319_Grams4 : (treeFast47 host319 tags319_4 + 0) = -41943050368501088197803652480880640 := by
  rw [add_zero]
  exact ((treeFastOK47 host319 tags319_4).trans (boostFastOK47 host319 tags319_4).symm).trans halfNumber319_47

theorem number319_Grams5 : (symFast48 host319 tags319_3 + 0) = 230093986052650394486095358535014400 := by
  rw [add_zero]
  exact ((symFastOK48 host319 tags319_3).trans (quadFastOK48 host319 computedSymm319 tags319_3 tagOK319_3).symm).trans halfNumber319_48

theorem number319_Grams6 : (treeFast49 host319 tags319_4 + 0) = 227232708138213840381957437288079360 := by
  rw [add_zero]
  exact ((treeFastOK49 host319 tags319_4).trans (boostFastOK49 host319 tags319_4).symm).trans halfNumber319_49

theorem number319_Grams7 : (treeFast50 host319 tags319_4 + 0) = 27715165611117660265251248209244160 := by
  rw [add_zero]
  exact ((treeFastOK50 host319 tags319_4).trans (halfFastOK50 host319 tags319_4).symm).trans halfNumber319_50

theorem number319_Grams8 : (treeFast51 host319 tags319_4 + 0) = -126903213929387490154237709393725440 := by
  rw [add_zero]
  exact ((treeFastOK51 host319 tags319_4).trans (boostFastOK51 host319 tags319_4).symm).trans halfNumber319_51

theorem number319_Grams9 : (symFast53 host319 tags319_3 + 0) = 36455455792346627165575131579801600 := by
  rw [add_zero]
  exact ((symFastOK53 host319 tags319_3).trans (quadFastOK53 host319 computedSymm319 tags319_3 tagOK319_3).symm).trans halfNumber319_53

theorem number319_Grams10 : (symFast54 host319 tags319_3 + 0) = -208551938008454170702423748886528000 := by
  rw [add_zero]
  exact ((symFastOK54 host319 tags319_3).trans (quadFastOK54 host319 computedSymm319 tags319_3 tagOK319_3).symm).trans halfNumber319_54

end Erdos23Certificate90H8Core
