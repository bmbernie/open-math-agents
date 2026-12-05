import Erdos23Certificate90H8CoreHost332GramsMemoPureB38B41B47B49B510
import Erdos23Certificate90H8CoreHost332GramsMemoPureB38B41B47B49B511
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

private theorem computedSymm332 : Symmetric host332 := by
  have eq : host332 = Erdos23Enumeration.matrix 8 72115 := Erdos23Certificate90H8.padded_eq 72115 padding332 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number332_Grams0 : (treeFast38 host332 tags332_4 + 0) = -444681304691898888599362900931358720 := by
  rw [add_zero]
  exact ((treeFastOK38 host332 tags332_4).trans (boostFastOK38 host332 tags332_4).symm).trans halfNumber332_38

theorem number332_Grams1 : (treeFast41 host332 tags332_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host332 tags332_4).trans (boostFastOK41 host332 tags332_4).symm).trans halfNumber332_41

theorem number332_Grams2 : (symFast44 host332 tags332_2 + 0) = -29764325365017000465522655759564800 := by
  rw [add_zero]
  exact ((symFastOK44 host332 tags332_2).trans (quadFastOK44 host332 computedSymm332 tags332_2 tagOK332_2).symm).trans halfNumber332_44

theorem number332_Grams3 : (treeFast46 host332 tags332_4 + 0) = 1448377149951261739242769131309957120 := by
  rw [add_zero]
  exact ((treeFastOK46 host332 tags332_4).trans (halfFastOK46 host332 tags332_4).symm).trans halfNumber332_46

theorem number332_Grams4 : (treeFast47 host332 tags332_4 + 0) = -69262768438888703342540788620656640 := by
  rw [add_zero]
  exact ((treeFastOK47 host332 tags332_4).trans (boostFastOK47 host332 tags332_4).symm).trans halfNumber332_47

theorem number332_Grams5 : (symFast48 host332 tags332_3 + 0) = 56438132030376919037075433039667200 := by
  rw [add_zero]
  exact ((symFastOK48 host332 tags332_3).trans (quadFastOK48 host332 computedSymm332 tags332_3 tagOK332_3).symm).trans halfNumber332_48

theorem number332_Grams6 : (treeFast49 host332 tags332_4 + 0) = 2599756121455853780821453837992345600 := by
  rw [add_zero]
  exact ((treeFastOK49 host332 tags332_4).trans (boostFastOK49 host332 tags332_4).symm).trans halfNumber332_49

theorem number332_Grams7 : (treeFast50 host332 tags332_4 + 0) = -753151902418916892300234794198630400 := by
  rw [add_zero]
  exact ((treeFastOK50 host332 tags332_4).trans (halfFastOK50 host332 tags332_4).symm).trans halfNumber332_50

theorem number332_Grams8 : (treeFast51 host332 tags332_4 + 0) = 538164922151623929264858735501096960 := by
  rw [add_zero]
  exact ((treeFastOK51 host332 tags332_4).trans (boostFastOK51 host332 tags332_4).symm).trans halfNumber332_51

theorem number332_Grams9 : (symFast53 host332 tags332_3 + 0) = 46225503147225379202928852536217600 := by
  rw [add_zero]
  exact ((symFastOK53 host332 tags332_3).trans (quadFastOK53 host332 computedSymm332 tags332_3 tagOK332_3).symm).trans halfNumber332_53

theorem number332_Grams10 : (symFast54 host332 tags332_3 + 0) = 343560488612294631901045453140787200 := by
  rw [add_zero]
  exact ((symFastOK54 host332 tags332_3).trans (quadFastOK54 host332 computedSymm332 tags332_3 tagOK332_3).symm).trans halfNumber332_54

end Erdos23Certificate90H8Core
