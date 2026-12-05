import Erdos23Certificate90H8CoreHost244GramsMemoPureB51
import Erdos23Certificate90H8CoreHalf38Proof
import Erdos23Certificate90H8CoreHalf41Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreHalf47Proof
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

private theorem computedSymm244 : Symmetric host244 := by
  have eq : host244 = Erdos23Enumeration.matrix 8 34080883 := Erdos23Certificate90H8.padded_eq 34080883 padding244 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number244_Grams0 : (treeFast38 host244 tags244_4 + 0) = 135707853190853700177266733379430400 := by
  rw [add_zero]
  exact ((treeFastOK38 host244 tags244_4).trans (halfFastOK38 host244 tags244_4).symm).trans halfNumber244_38

theorem number244_Grams1 : (treeFast41 host244 tags244_4 + 0) = 445300699184849127836597322119270400 := by
  rw [add_zero]
  exact ((treeFastOK41 host244 tags244_4).trans (halfFastOK41 host244 tags244_4).symm).trans halfNumber244_41

theorem number244_Grams2 : (symFast44 host244 tags244_2 + 0) = 75500628263117124322360638003609600 := by
  rw [add_zero]
  exact ((symFastOK44 host244 tags244_2).trans (quadFastOK44 host244 computedSymm244 tags244_2 tagOK244_2).symm).trans halfNumber244_44

theorem number244_Grams3 : (treeFast46 host244 tags244_4 + 0) = -10677257951672500160427570278338560 := by
  rw [add_zero]
  exact ((treeFastOK46 host244 tags244_4).trans (halfFastOK46 host244 tags244_4).symm).trans halfNumber244_46

theorem number244_Grams4 : (treeFast47 host244 tags244_4 + 0) = -145859847599174068935447786122711040 := by
  rw [add_zero]
  exact ((treeFastOK47 host244 tags244_4).trans (halfFastOK47 host244 tags244_4).symm).trans halfNumber244_47

theorem number244_Grams5 : (symFast48 host244 tags244_3 + 0) = -7785026741740878106031811071692800 := by
  rw [add_zero]
  exact ((symFastOK48 host244 tags244_3).trans (quadFastOK48 host244 computedSymm244 tags244_3 tagOK244_3).symm).trans halfNumber244_48

theorem number244_Grams6 : (treeFast49 host244 tags244_4 + 0) = -468717104377263865081367558401781760 := by
  rw [add_zero]
  exact ((treeFastOK49 host244 tags244_4).trans (halfFastOK49 host244 tags244_4).symm).trans halfNumber244_49

theorem number244_Grams7 : (treeFast50 host244 tags244_4 + 0) = 55539913448049072742164753257840640 := by
  rw [add_zero]
  exact ((treeFastOK50 host244 tags244_4).trans (halfFastOK50 host244 tags244_4).symm).trans halfNumber244_50

theorem number244_Grams8 : (treeFast51 host244 tags244_4 + 0) = 57243988858915667273768644171944960 := by
  rw [add_zero]
  exact ((treeFastOK51 host244 tags244_4).trans (boostFastOK51 host244 tags244_4).symm).trans halfNumber244_51

theorem number244_Grams9 : (symFast53 host244 tags244_3 + 0) = -139351361775267099485859112760371200 := by
  rw [add_zero]
  exact ((symFastOK53 host244 tags244_3).trans (quadFastOK53 host244 computedSymm244 tags244_3 tagOK244_3).symm).trans halfNumber244_53

theorem number244_Grams10 : (symFast54 host244 tags244_3 + 0) = -315559051451330794636972989579264000 := by
  rw [add_zero]
  exact ((symFastOK54 host244 tags244_3).trans (quadFastOK54 host244 computedSymm244 tags244_3 tagOK244_3).symm).trans halfNumber244_54

end Erdos23Certificate90H8Core
