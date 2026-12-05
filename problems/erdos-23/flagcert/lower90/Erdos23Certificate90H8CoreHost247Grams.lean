import Erdos23Certificate90H8CoreHost247GramsMixedPure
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

private theorem computedSymm247 : Symmetric host247 := by
  have eq : host247 = Erdos23Enumeration.matrix 8 8307 := Erdos23Certificate90H8.padded_eq 8307 padding247 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number247_Grams0 : (treeFast38 host247 tags247_4 + 0) = -611433023812211736891763005401948160 := by
  rw [add_zero]
  exact ((treeFastOK38 host247 tags247_4).trans (halfFastOK38 host247 tags247_4).symm).trans halfNumber247_38

theorem number247_Grams1 : (treeFast41 host247 tags247_4 + 0) = 629168010962701196495949644583751680 := by
  rw [add_zero]
  exact ((treeFastOK41 host247 tags247_4).trans (halfFastOK41 host247 tags247_4).symm).trans halfNumber247_41

theorem number247_Grams2 : (symFast44 host247 tags247_2 + 0) = 41171981680497601499956344609177600 := by
  rw [add_zero]
  exact ((symFastOK44 host247 tags247_2).trans (quadFastOK44 host247 computedSymm247 tags247_2 tagOK247_2).symm).trans halfNumber247_44

theorem number247_Grams3 : (treeFast46 host247 tags247_4 + 0) = 363764927719608039359260891862999040 := by
  rw [add_zero]
  exact ((treeFastOK46 host247 tags247_4).trans (halfFastOK46 host247 tags247_4).symm).trans halfNumber247_46

theorem number247_Grams4 : (treeFast47 host247 tags247_4 + 0) = -274772039648573359197395506429009920 := by
  rw [add_zero]
  exact ((treeFastOK47 host247 tags247_4).trans (halfFastOK47 host247 tags247_4).symm).trans halfNumber247_47

theorem number247_Grams5 : (symFast48 host247 tags247_3 + 0) = 106240760864691899701697124492902400 := by
  rw [add_zero]
  exact ((symFastOK48 host247 tags247_3).trans (quadFastOK48 host247 computedSymm247 tags247_3 tagOK247_3).symm).trans halfNumber247_48

theorem number247_Grams6 : (treeFast49 host247 tags247_4 + 0) = -567957749568427498768188420562698240 := by
  rw [add_zero]
  exact ((treeFastOK49 host247 tags247_4).trans (halfFastOK49 host247 tags247_4).symm).trans halfNumber247_49

theorem number247_Grams7 : (treeFast50 host247 tags247_4 + 0) = 1029743313119000493093247851704401920 := by
  rw [add_zero]
  exact ((treeFastOK50 host247 tags247_4).trans (halfFastOK50 host247 tags247_4).symm).trans halfNumber247_50

theorem number247_Grams8 : (treeFast51 host247 tags247_4 + 0) = 189250583565686594266377722918522880 := by
  rw [add_zero]
  exact ((treeFastOK51 host247 tags247_4).trans (halfFastOK51 host247 tags247_4).symm).trans halfNumber247_51

theorem number247_Grams9 : (symFast53 host247 tags247_3 + 0) = 366170131895986495394077122748108800 := by
  rw [add_zero]
  exact ((symFastOK53 host247 tags247_3).trans (quadFastOK53 host247 computedSymm247 tags247_3 tagOK247_3).symm).trans halfNumber247_53

theorem number247_Grams10 : (symFast54 host247 tags247_3 + 0) = 747613265552843047531817461029273600 := by
  rw [add_zero]
  exact ((symFastOK54 host247 tags247_3).trans (quadFastOK54 host247 computedSymm247 tags247_3 tagOK247_3).symm).trans halfNumber247_54

end Erdos23Certificate90H8Core
