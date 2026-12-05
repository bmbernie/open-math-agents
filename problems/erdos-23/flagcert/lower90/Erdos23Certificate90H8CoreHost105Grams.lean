import Erdos23Certificate90H8CoreHost105GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm105 : Symmetric host105 := by
  have eq : host105 = Erdos23Enumeration.matrix 8 418067 := Erdos23Certificate90H8.padded_eq 418067 padding105 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number105_Grams0 : (treeFast38 host105 tags105_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host105 tags105_4).trans (boostFastOK38 host105 tags105_4).symm).trans halfNumber105_38

theorem number105_Grams1 : (treeFast41 host105 tags105_4 + 0) = -248982553063542003426409007645061120 := by
  rw [add_zero]
  exact ((treeFastOK41 host105 tags105_4).trans (boostFastOK41 host105 tags105_4).symm).trans halfNumber105_41

theorem number105_Grams2 : (symFast44 host105 tags105_2 + 0) = -69829668658374116097958189557350400 := by
  rw [add_zero]
  exact ((symFastOK44 host105 tags105_2).trans (quadFastOK44 host105 computedSymm105 tags105_2 tagOK105_2).symm).trans halfNumber105_44

theorem number105_Grams3 : (treeFast46 host105 tags105_4 + 0) = 70596775607227408437396057925263360 := by
  rw [add_zero]
  exact ((treeFastOK46 host105 tags105_4).trans (halfFastOK46 host105 tags105_4).symm).trans halfNumber105_46

theorem number105_Grams4 : (treeFast47 host105 tags105_4 + 0) = 92465437547401596867306192673382400 := by
  rw [add_zero]
  exact ((treeFastOK47 host105 tags105_4).trans (boostFastOK47 host105 tags105_4).symm).trans halfNumber105_47

theorem number105_Grams5 : (symFast48 host105 tags105_3 + 0) = -45280926217517817508247283308236800 := by
  rw [add_zero]
  exact ((symFastOK48 host105 tags105_3).trans (quadFastOK48 host105 computedSymm105 tags105_3 tagOK105_3).symm).trans halfNumber105_48

theorem number105_Grams6 : (treeFast49 host105 tags105_4 + 0) = -362208537964873733043996201068789760 := by
  rw [add_zero]
  exact ((treeFastOK49 host105 tags105_4).trans (boostFastOK49 host105 tags105_4).symm).trans halfNumber105_49

theorem number105_Grams7 : (treeFast50 host105 tags105_4 + 0) = 315187425064912680146140153388974080 := by
  rw [add_zero]
  exact ((treeFastOK50 host105 tags105_4).trans (halfFastOK50 host105 tags105_4).symm).trans halfNumber105_50

theorem number105_Grams8 : (treeFast51 host105 tags105_4 + 0) = 149753301627435435324662943786485760 := by
  rw [add_zero]
  exact ((treeFastOK51 host105 tags105_4).trans (boostFastOK51 host105 tags105_4).symm).trans halfNumber105_51

theorem number105_Grams9 : (symFast53 host105 tags105_3 + 0) = -292211605854229550690269276430745600 := by
  rw [add_zero]
  exact ((symFastOK53 host105 tags105_3).trans (quadFastOK53 host105 computedSymm105 tags105_3 tagOK105_3).symm).trans halfNumber105_53

theorem number105_Grams10 : (symFast54 host105 tags105_3 + 0) = 279087764437057594369858465893580800 := by
  rw [add_zero]
  exact ((symFastOK54 host105 tags105_3).trans (quadFastOK54 host105 computedSymm105 tags105_3 tagOK105_3).symm).trans halfNumber105_54

end Erdos23Certificate90H8Core
