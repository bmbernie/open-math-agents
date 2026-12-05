import Erdos23Certificate90H8CoreHost091GramsMemoPureB38B41B51
import Erdos23Certificate90H8CoreBoost38Proof
import Erdos23Certificate90H8CoreBoost41Proof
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

private theorem computedSymm91 : Symmetric host91 := by
  have eq : host91 = Erdos23Enumeration.matrix 8 201384211 := Erdos23Certificate90H8.padded_eq 201384211 padding91 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number91_Grams0 : (treeFast38 host91 tags91_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host91 tags91_4).trans (boostFastOK38 host91 tags91_4).symm).trans halfNumber91_38

theorem number91_Grams1 : (treeFast41 host91 tags91_4 + 0) = -2615675362117976429855603353323601920 := by
  rw [add_zero]
  exact ((treeFastOK41 host91 tags91_4).trans (boostFastOK41 host91 tags91_4).symm).trans halfNumber91_41

theorem number91_Grams2 : (symFast44 host91 tags91_2 + 0) = -93568824625986619529500533768192000 := by
  rw [add_zero]
  exact ((symFastOK44 host91 tags91_2).trans (quadFastOK44 host91 computedSymm91 tags91_2 tagOK91_2).symm).trans halfNumber91_44

theorem number91_Grams3 : (treeFast46 host91 tags91_4 + 0) = 518031053900701825905605604433305600 := by
  rw [add_zero]
  exact ((treeFastOK46 host91 tags91_4).trans (halfFastOK46 host91 tags91_4).symm).trans halfNumber91_46

theorem number91_Grams4 : (treeFast47 host91 tags91_4 + 0) = 242849635584316043906267910156165120 := by
  rw [add_zero]
  exact ((treeFastOK47 host91 tags91_4).trans (halfFastOK47 host91 tags91_4).symm).trans halfNumber91_47

theorem number91_Grams5 : (symFast48 host91 tags91_3 + 0) = 69273840670372315483486911395942400 := by
  rw [add_zero]
  exact ((symFastOK48 host91 tags91_3).trans (quadFastOK48 host91 computedSymm91 tags91_3 tagOK91_3).symm).trans halfNumber91_48

theorem number91_Grams6 : (treeFast49 host91 tags91_4 + 0) = -590233645959475252697421739311144960 := by
  rw [add_zero]
  exact ((treeFastOK49 host91 tags91_4).trans (halfFastOK49 host91 tags91_4).symm).trans halfNumber91_49

theorem number91_Grams7 : (treeFast50 host91 tags91_4 + 0) = 302234311089691074684058471663288320 := by
  rw [add_zero]
  exact ((treeFastOK50 host91 tags91_4).trans (halfFastOK50 host91 tags91_4).symm).trans halfNumber91_50

theorem number91_Grams8 : (treeFast51 host91 tags91_4 + 0) = -51176293980661358518523479420815360 := by
  rw [add_zero]
  exact ((treeFastOK51 host91 tags91_4).trans (boostFastOK51 host91 tags91_4).symm).trans halfNumber91_51

theorem number91_Grams9 : (symFast53 host91 tags91_3 + 0) = -167761187369165470143408666525388800 := by
  rw [add_zero]
  exact ((symFastOK53 host91 tags91_3).trans (quadFastOK53 host91 computedSymm91 tags91_3 tagOK91_3).symm).trans halfNumber91_53

theorem number91_Grams10 : (symFast54 host91 tags91_3 + 0) = -493010256117181538649838072135680000 := by
  rw [add_zero]
  exact ((symFastOK54 host91 tags91_3).trans (quadFastOK54 host91 computedSymm91 tags91_3 tagOK91_3).symm).trans halfNumber91_54

end Erdos23Certificate90H8Core
