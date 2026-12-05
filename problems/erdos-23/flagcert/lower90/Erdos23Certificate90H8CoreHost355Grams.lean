import Erdos23Certificate90H8CoreHost355GramsMixedPure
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

private theorem computedSymm355 : Symmetric host355 := by
  have eq : host355 = Erdos23Enumeration.matrix 8 2139571 := Erdos23Certificate90H8.padded_eq 2139571 padding355 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number355_Grams0 : (treeFast38 host355 tags355_4 + 0) = 416175921400794961739909400114554880 := by
  rw [add_zero]
  exact ((treeFastOK38 host355 tags355_4).trans (halfFastOK38 host355 tags355_4).symm).trans halfNumber355_38

theorem number355_Grams1 : (treeFast41 host355 tags355_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host355 tags355_4).trans (halfFastOK41 host355 tags355_4).symm).trans halfNumber355_41

theorem number355_Grams2 : (symFast44 host355 tags355_2 + 0) = -84601973229582169705589641293004800 := by
  rw [add_zero]
  exact ((symFastOK44 host355 tags355_2).trans (quadFastOK44 host355 computedSymm355 tags355_2 tagOK355_2).symm).trans halfNumber355_44

theorem number355_Grams3 : (treeFast46 host355 tags355_4 + 0) = 346206203384701892194115795782103040 := by
  rw [add_zero]
  exact ((treeFastOK46 host355 tags355_4).trans (halfFastOK46 host355 tags355_4).symm).trans halfNumber355_46

theorem number355_Grams4 : (treeFast47 host355 tags355_4 + 0) = 825809591941425399493714220307517440 := by
  rw [add_zero]
  exact ((treeFastOK47 host355 tags355_4).trans (halfFastOK47 host355 tags355_4).symm).trans halfNumber355_47

theorem number355_Grams5 : (symFast48 host355 tags355_3 + 0) = 169162987365196190315400129790003200 := by
  rw [add_zero]
  exact ((symFastOK48 host355 tags355_3).trans (quadFastOK48 host355 computedSymm355 tags355_3 tagOK355_3).symm).trans halfNumber355_48

theorem number355_Grams6 : (treeFast49 host355 tags355_4 + 0) = 130048640611370681553187163913830400 := by
  rw [add_zero]
  exact ((treeFastOK49 host355 tags355_4).trans (halfFastOK49 host355 tags355_4).symm).trans halfNumber355_49

theorem number355_Grams7 : (treeFast50 host355 tags355_4 + 0) = -238860372456981125644079369569812480 := by
  rw [add_zero]
  exact ((treeFastOK50 host355 tags355_4).trans (halfFastOK50 host355 tags355_4).symm).trans halfNumber355_50

theorem number355_Grams8 : (treeFast51 host355 tags355_4 + 0) = -154428305368997247055564867911275520 := by
  rw [add_zero]
  exact ((treeFastOK51 host355 tags355_4).trans (halfFastOK51 host355 tags355_4).symm).trans halfNumber355_51

theorem number355_Grams9 : (symFast53 host355 tags355_3 + 0) = -136455004514860731892197121658572800 := by
  rw [add_zero]
  exact ((symFastOK53 host355 tags355_3).trans (quadFastOK53 host355 computedSymm355 tags355_3 tagOK355_3).symm).trans halfNumber355_53

theorem number355_Grams10 : (symFast54 host355 tags355_3 + 0) = 88664841972301196373457970272665600 := by
  rw [add_zero]
  exact ((symFastOK54 host355 tags355_3).trans (quadFastOK54 host355 computedSymm355 tags355_3 tagOK355_3).symm).trans halfNumber355_54

end Erdos23Certificate90H8Core
