import Erdos23Certificate90H8CoreHost317GramsMemoPureB38B41B47B49B510
import Erdos23Certificate90H8CoreHost317GramsMemoPureB38B41B47B49B511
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

private theorem computedSymm317 : Symmetric host317 := by
  have eq : host317 = Erdos23Enumeration.matrix 8 4262323 := Erdos23Certificate90H8.padded_eq 4262323 padding317 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number317_Grams0 : (treeFast38 host317 tags317_4 + 0) = 191726140522029367066118842669056000 := by
  rw [add_zero]
  exact ((treeFastOK38 host317 tags317_4).trans (boostFastOK38 host317 tags317_4).symm).trans halfNumber317_38

theorem number317_Grams1 : (treeFast41 host317 tags317_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host317 tags317_4).trans (boostFastOK41 host317 tags317_4).symm).trans halfNumber317_41

theorem number317_Grams2 : (symFast44 host317 tags317_2 + 0) = 349549303039337836022544625935974400 := by
  rw [add_zero]
  exact ((symFastOK44 host317 tags317_2).trans (quadFastOK44 host317 computedSymm317 tags317_2 tagOK317_2).symm).trans halfNumber317_44

theorem number317_Grams3 : (treeFast46 host317 tags317_4 + 0) = 687950922217043776345146660452290560 := by
  rw [add_zero]
  exact ((treeFastOK46 host317 tags317_4).trans (halfFastOK46 host317 tags317_4).symm).trans halfNumber317_46

theorem number317_Grams4 : (treeFast47 host317 tags317_4 + 0) = -1092792813565426925873106531524935680 := by
  rw [add_zero]
  exact ((treeFastOK47 host317 tags317_4).trans (boostFastOK47 host317 tags317_4).symm).trans halfNumber317_47

theorem number317_Grams5 : (symFast48 host317 tags317_3 + 0) = 1099215679360626807639792338100787200 := by
  rw [add_zero]
  exact ((symFastOK48 host317 tags317_3).trans (quadFastOK48 host317 computedSymm317 tags317_3 tagOK317_3).symm).trans halfNumber317_48

theorem number317_Grams6 : (treeFast49 host317 tags317_4 + 0) = -5912721775651248532395880609541529600 := by
  rw [add_zero]
  exact ((treeFastOK49 host317 tags317_4).trans (boostFastOK49 host317 tags317_4).symm).trans halfNumber317_49

theorem number317_Grams7 : (treeFast50 host317 tags317_4 + 0) = 5304837701897279054792712471509913600 := by
  rw [add_zero]
  exact ((treeFastOK50 host317 tags317_4).trans (halfFastOK50 host317 tags317_4).symm).trans halfNumber317_50

theorem number317_Grams8 : (treeFast51 host317 tags317_4 + 0) = 1571769499085569134932238720675486720 := by
  rw [add_zero]
  exact ((treeFastOK51 host317 tags317_4).trans (boostFastOK51 host317 tags317_4).symm).trans halfNumber317_51

theorem number317_Grams9 : (symFast53 host317 tags317_3 + 0) = -276206800580146130109155716702003200 := by
  rw [add_zero]
  exact ((symFastOK53 host317 tags317_3).trans (quadFastOK53 host317 computedSymm317 tags317_3 tagOK317_3).symm).trans halfNumber317_53

theorem number317_Grams10 : (symFast54 host317 tags317_3 + 0) = 1224075160368638647676384223972556800 := by
  rw [add_zero]
  exact ((symFastOK54 host317 tags317_3).trans (quadFastOK54 host317 computedSymm317 tags317_3 tagOK317_3).symm).trans halfNumber317_54

end Erdos23Certificate90H8Core
