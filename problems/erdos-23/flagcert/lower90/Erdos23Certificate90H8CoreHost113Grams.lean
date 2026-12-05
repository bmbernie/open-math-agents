import Erdos23Certificate90H8CoreHost113GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm113 : Symmetric host113 := by
  have eq : host113 = Erdos23Enumeration.matrix 8 3146515 := Erdos23Certificate90H8.padded_eq 3146515 padding113 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number113_Grams0 : (treeFast38 host113 tags113_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host113 tags113_4).trans (boostFastOK38 host113 tags113_4).symm).trans halfNumber113_38

theorem number113_Grams1 : (treeFast41 host113 tags113_4 + 0) = 915099429146213899760239332777093120 := by
  rw [add_zero]
  exact ((treeFastOK41 host113 tags113_4).trans (boostFastOK41 host113 tags113_4).symm).trans halfNumber113_41

theorem number113_Grams2 : (symFast44 host113 tags113_2 + 0) = -49930709756861499506157237814886400 := by
  rw [add_zero]
  exact ((symFastOK44 host113 tags113_2).trans (quadFastOK44 host113 computedSymm113 tags113_2 tagOK113_2).symm).trans halfNumber113_44

theorem number113_Grams3 : (treeFast46 host113 tags113_4 + 0) = -557055638419954473829621488868392960 := by
  rw [add_zero]
  exact ((treeFastOK46 host113 tags113_4).trans (halfFastOK46 host113 tags113_4).symm).trans halfNumber113_46

theorem number113_Grams4 : (treeFast47 host113 tags113_4 + 0) = -129125640406285065650665928108175360 := by
  rw [add_zero]
  exact ((treeFastOK47 host113 tags113_4).trans (boostFastOK47 host113 tags113_4).symm).trans halfNumber113_47

theorem number113_Grams5 : (symFast48 host113 tags113_3 + 0) = -142698325644549345683469339909734400 := by
  rw [add_zero]
  exact ((symFastOK48 host113 tags113_3).trans (quadFastOK48 host113 computedSymm113 tags113_3 tagOK113_3).symm).trans halfNumber113_48

theorem number113_Grams6 : (treeFast49 host113 tags113_4 + 0) = 660170336848274031167596833707765760 := by
  rw [add_zero]
  exact ((treeFastOK49 host113 tags113_4).trans (boostFastOK49 host113 tags113_4).symm).trans halfNumber113_49

theorem number113_Grams7 : (treeFast50 host113 tags113_4 + 0) = -435523595687824525945502852251238400 := by
  rw [add_zero]
  exact ((treeFastOK50 host113 tags113_4).trans (halfFastOK50 host113 tags113_4).symm).trans halfNumber113_50

theorem number113_Grams8 : (treeFast51 host113 tags113_4 + 0) = 5950698920770616705587403386859520 := by
  rw [add_zero]
  exact ((treeFastOK51 host113 tags113_4).trans (boostFastOK51 host113 tags113_4).symm).trans halfNumber113_51

theorem number113_Grams9 : (symFast53 host113 tags113_3 + 0) = -27898098397084426117344690555187200 := by
  rw [add_zero]
  exact ((symFastOK53 host113 tags113_3).trans (quadFastOK53 host113 computedSymm113 tags113_3 tagOK113_3).symm).trans halfNumber113_53

theorem number113_Grams10 : (symFast54 host113 tags113_3 + 0) = -282620541219299075795018849486438400 := by
  rw [add_zero]
  exact ((symFastOK54 host113 tags113_3).trans (quadFastOK54 host113 computedSymm113 tags113_3 tagOK113_3).symm).trans halfNumber113_54

end Erdos23Certificate90H8Core
