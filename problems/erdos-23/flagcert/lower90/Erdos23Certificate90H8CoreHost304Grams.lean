import Erdos23Certificate90H8CoreHost304GramsMemoPureB38B41B47B51
import Erdos23Certificate90H8CoreBoost38Proof
import Erdos23Certificate90H8CoreBoost41Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreBoost47Proof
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

private theorem computedSymm304 : Symmetric host304 := by
  have eq : host304 = Erdos23Enumeration.matrix 8 4261299 := Erdos23Certificate90H8.padded_eq 4261299 padding304 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number304_Grams0 : (treeFast38 host304 tags304_4 + 0) = 333116079043979244054036214411315200 := by
  rw [add_zero]
  exact ((treeFastOK38 host304 tags304_4).trans (boostFastOK38 host304 tags304_4).symm).trans halfNumber304_38

theorem number304_Grams1 : (treeFast41 host304 tags304_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host304 tags304_4).trans (boostFastOK41 host304 tags304_4).symm).trans halfNumber304_41

theorem number304_Grams2 : (symFast44 host304 tags304_2 + 0) = -50602831697793826146536166083788800 := by
  rw [add_zero]
  exact ((symFastOK44 host304 tags304_2).trans (quadFastOK44 host304 computedSymm304 tags304_2 tagOK304_2).symm).trans halfNumber304_44

theorem number304_Grams3 : (treeFast46 host304 tags304_4 + 0) = -364223190709886692146461977672212480 := by
  rw [add_zero]
  exact ((treeFastOK46 host304 tags304_4).trans (halfFastOK46 host304 tags304_4).symm).trans halfNumber304_46

theorem number304_Grams4 : (treeFast47 host304 tags304_4 + 0) = 601680774050931224081743016303431680 := by
  rw [add_zero]
  exact ((treeFastOK47 host304 tags304_4).trans (boostFastOK47 host304 tags304_4).symm).trans halfNumber304_47

theorem number304_Grams5 : (symFast48 host304 tags304_3 + 0) = 241308951923553211852580050200576000 := by
  rw [add_zero]
  exact ((symFastOK48 host304 tags304_3).trans (quadFastOK48 host304 computedSymm304 tags304_3 tagOK304_3).symm).trans halfNumber304_48

theorem number304_Grams6 : (treeFast49 host304 tags304_4 + 0) = -563851866614365224498100880117514240 := by
  rw [add_zero]
  exact ((treeFastOK49 host304 tags304_4).trans (halfFastOK49 host304 tags304_4).symm).trans halfNumber304_49

theorem number304_Grams7 : (treeFast50 host304 tags304_4 + 0) = 595509232019263063084751510909952000 := by
  rw [add_zero]
  exact ((treeFastOK50 host304 tags304_4).trans (halfFastOK50 host304 tags304_4).symm).trans halfNumber304_50

theorem number304_Grams8 : (treeFast51 host304 tags304_4 + 0) = -312690945606175019104363520674222080 := by
  rw [add_zero]
  exact ((treeFastOK51 host304 tags304_4).trans (boostFastOK51 host304 tags304_4).symm).trans halfNumber304_51

theorem number304_Grams9 : (symFast53 host304 tags304_3 + 0) = -151897130178883483407017398839244800 := by
  rw [add_zero]
  exact ((symFastOK53 host304 tags304_3).trans (quadFastOK53 host304 computedSymm304 tags304_3 tagOK304_3).symm).trans halfNumber304_53

theorem number304_Grams10 : (symFast54 host304 tags304_3 + 0) = 26365750288774323152406922218700800 := by
  rw [add_zero]
  exact ((symFastOK54 host304 tags304_3).trans (quadFastOK54 host304 computedSymm304 tags304_3 tagOK304_3).symm).trans halfNumber304_54

end Erdos23Certificate90H8Core
