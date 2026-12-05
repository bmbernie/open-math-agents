import Erdos23Certificate90H8CoreHost329GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm329 : Symmetric host329 := by
  have eq : host329 = Erdos23Enumeration.matrix 8 4233651 := Erdos23Certificate90H8.padded_eq 4233651 padding329 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number329_Grams0 : (treeFast38 host329 tags329_4 + 0) = -648043707505202718704486428491878400 := by
  rw [add_zero]
  exact ((treeFastOK38 host329 tags329_4).trans (boostFastOK38 host329 tags329_4).symm).trans halfNumber329_38

theorem number329_Grams1 : (treeFast41 host329 tags329_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host329 tags329_4).trans (boostFastOK41 host329 tags329_4).symm).trans halfNumber329_41

theorem number329_Grams2 : (symFast44 host329 tags329_2 + 0) = -11705652187410968460757716059750400 := by
  rw [add_zero]
  exact ((symFastOK44 host329 tags329_2).trans (quadFastOK44 host329 computedSymm329 tags329_2 tagOK329_2).symm).trans halfNumber329_44

theorem number329_Grams3 : (treeFast46 host329 tags329_4 + 0) = 430860854705724229400682367884963840 := by
  rw [add_zero]
  exact ((treeFastOK46 host329 tags329_4).trans (halfFastOK46 host329 tags329_4).symm).trans halfNumber329_46

theorem number329_Grams4 : (treeFast47 host329 tags329_4 + 0) = 266820757146903080511014509555292160 := by
  rw [add_zero]
  exact ((treeFastOK47 host329 tags329_4).trans (boostFastOK47 host329 tags329_4).symm).trans halfNumber329_47

theorem number329_Grams5 : (symFast48 host329 tags329_3 + 0) = 90410157459103710463651423261900800 := by
  rw [add_zero]
  exact ((symFastOK48 host329 tags329_3).trans (quadFastOK48 host329 computedSymm329 tags329_3 tagOK329_3).symm).trans halfNumber329_48

theorem number329_Grams6 : (treeFast49 host329 tags329_4 + 0) = 292606696317513975784225550089297920 := by
  rw [add_zero]
  exact ((treeFastOK49 host329 tags329_4).trans (boostFastOK49 host329 tags329_4).symm).trans halfNumber329_49

theorem number329_Grams7 : (treeFast50 host329 tags329_4 + 0) = -209804916125089730050877050053120000 := by
  rw [add_zero]
  exact ((treeFastOK50 host329 tags329_4).trans (halfFastOK50 host329 tags329_4).symm).trans halfNumber329_50

theorem number329_Grams8 : (treeFast51 host329 tags329_4 + 0) = -361732153492244251280781492236881920 := by
  rw [add_zero]
  exact ((treeFastOK51 host329 tags329_4).trans (boostFastOK51 host329 tags329_4).symm).trans halfNumber329_51

theorem number329_Grams9 : (symFast53 host329 tags329_3 + 0) = -42050797383239834828923169086924800 := by
  rw [add_zero]
  exact ((symFastOK53 host329 tags329_3).trans (quadFastOK53 host329 computedSymm329 tags329_3 tagOK329_3).symm).trans halfNumber329_53

theorem number329_Grams10 : (symFast54 host329 tags329_3 + 0) = -153599855776709313217881552932044800 := by
  rw [add_zero]
  exact ((symFastOK54 host329 tags329_3).trans (quadFastOK54 host329 computedSymm329 tags329_3 tagOK329_3).symm).trans halfNumber329_54

end Erdos23Certificate90H8Core
