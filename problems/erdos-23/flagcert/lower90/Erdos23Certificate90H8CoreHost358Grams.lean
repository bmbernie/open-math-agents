import Erdos23Certificate90H8CoreHost358GramsMixedPure0
import Erdos23Certificate90H8CoreHost358GramsMixedPure1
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

private theorem computedSymm358 : Symmetric host358 := by
  have eq : host358 = Erdos23Enumeration.matrix 8 33596851 := Erdos23Certificate90H8.padded_eq 33596851 padding358 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number358_Grams0 : (treeFast38 host358 tags358_4 + 0) = 280801064364641637742673232615567360 := by
  rw [add_zero]
  exact ((treeFastOK38 host358 tags358_4).trans (halfFastOK38 host358 tags358_4).symm).trans halfNumber358_38

theorem number358_Grams1 : (treeFast41 host358 tags358_4 + 0) = 237901204934239458014979107945656320 := by
  rw [add_zero]
  exact ((treeFastOK41 host358 tags358_4).trans (halfFastOK41 host358 tags358_4).symm).trans halfNumber358_41

theorem number358_Grams2 : (symFast44 host358 tags358_2 + 0) = 78665352752492705730149557921382400 := by
  rw [add_zero]
  exact ((symFastOK44 host358 tags358_2).trans (quadFastOK44 host358 computedSymm358 tags358_2 tagOK358_2).symm).trans halfNumber358_44

theorem number358_Grams3 : (treeFast46 host358 tags358_4 + 0) = 69942050183577233501710767952957440 := by
  rw [add_zero]
  exact ((treeFastOK46 host358 tags358_4).trans (halfFastOK46 host358 tags358_4).symm).trans halfNumber358_46

theorem number358_Grams4 : (treeFast47 host358 tags358_4 + 0) = 75010602026329304152076494661099520 := by
  rw [add_zero]
  exact ((treeFastOK47 host358 tags358_4).trans (halfFastOK47 host358 tags358_4).symm).trans halfNumber358_47

theorem number358_Grams5 : (symFast48 host358 tags358_3 + 0) = 144761180390229161380500502241587200 := by
  rw [add_zero]
  exact ((symFastOK48 host358 tags358_3).trans (quadFastOK48 host358 computedSymm358 tags358_3 tagOK358_3).symm).trans halfNumber358_48

theorem number358_Grams6 : (treeFast49 host358 tags358_4 + 0) = 567859537411694963731896027095162880 := by
  rw [add_zero]
  exact ((treeFastOK49 host358 tags358_4).trans (halfFastOK49 host358 tags358_4).symm).trans halfNumber358_49

theorem number358_Grams7 : (treeFast50 host358 tags358_4 + 0) = 285063720472105157248583337280143360 := by
  rw [add_zero]
  exact ((treeFastOK50 host358 tags358_4).trans (halfFastOK50 host358 tags358_4).symm).trans halfNumber358_50

theorem number358_Grams8 : (treeFast51 host358 tags358_4 + 0) = 46392560895445986504609997795998720 := by
  rw [add_zero]
  exact ((treeFastOK51 host358 tags358_4).trans (halfFastOK51 host358 tags358_4).symm).trans halfNumber358_51

theorem number358_Grams9 : (symFast53 host358 tags358_3 + 0) = -240204053394917373786614257657651200 := by
  rw [add_zero]
  exact ((symFastOK53 host358 tags358_3).trans (quadFastOK53 host358 computedSymm358 tags358_3 tagOK358_3).symm).trans halfNumber358_53

theorem number358_Grams10 : (symFast54 host358 tags358_3 + 0) = 12874802728414358389782963467059200 := by
  rw [add_zero]
  exact ((symFastOK54 host358 tags358_3).trans (quadFastOK54 host358 computedSymm358 tags358_3 tagOK358_3).symm).trans halfNumber358_54

end Erdos23Certificate90H8Core
