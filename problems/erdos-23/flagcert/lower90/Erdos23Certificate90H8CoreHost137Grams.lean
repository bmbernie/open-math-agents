import Erdos23Certificate90H8CoreHost137GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm137 : Symmetric host137 := by
  have eq : host137 = Erdos23Enumeration.matrix 8 26281747 := Erdos23Certificate90H8.padded_eq 26281747 padding137 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number137_Grams0 : (treeFast38 host137 tags137_4 + 0) = -381356655971378009457665178142617600 := by
  rw [add_zero]
  exact ((treeFastOK38 host137 tags137_4).trans (boostFastOK38 host137 tags137_4).symm).trans halfNumber137_38

theorem number137_Grams1 : (treeFast41 host137 tags137_4 + 0) = 406312487335920438445166569509580800 := by
  rw [add_zero]
  exact ((treeFastOK41 host137 tags137_4).trans (boostFastOK41 host137 tags137_4).symm).trans halfNumber137_41

theorem number137_Grams2 : (symFast44 host137 tags137_2 + 0) = -7017605080327638447523148228198400 := by
  rw [add_zero]
  exact ((symFastOK44 host137 tags137_2).trans (quadFastOK44 host137 computedSymm137 tags137_2 tagOK137_2).symm).trans halfNumber137_44

theorem number137_Grams3 : (treeFast46 host137 tags137_4 + 0) = 514478916638451847498919692895354880 := by
  rw [add_zero]
  exact ((treeFastOK46 host137 tags137_4).trans (halfFastOK46 host137 tags137_4).symm).trans halfNumber137_46

theorem number137_Grams4 : (treeFast47 host137 tags137_4 + 0) = 345400676891685496503713769295319040 := by
  rw [add_zero]
  exact ((treeFastOK47 host137 tags137_4).trans (boostFastOK47 host137 tags137_4).symm).trans halfNumber137_47

theorem number137_Grams5 : (symFast48 host137 tags137_3 + 0) = 2770002721238460652026285228748800 := by
  rw [add_zero]
  exact ((symFastOK48 host137 tags137_3).trans (quadFastOK48 host137 computedSymm137 tags137_3 tagOK137_3).symm).trans halfNumber137_48

theorem number137_Grams6 : (treeFast49 host137 tags137_4 + 0) = 13150941560270071155827603480494080 := by
  rw [add_zero]
  exact ((treeFastOK49 host137 tags137_4).trans (boostFastOK49 host137 tags137_4).symm).trans halfNumber137_49

theorem number137_Grams7 : (treeFast50 host137 tags137_4 + 0) = -776115039553807642384484754459648000 := by
  rw [add_zero]
  exact ((treeFastOK50 host137 tags137_4).trans (halfFastOK50 host137 tags137_4).symm).trans halfNumber137_50

theorem number137_Grams8 : (treeFast51 host137 tags137_4 + 0) = 25869749332994349668710973617244160 := by
  rw [add_zero]
  exact ((treeFastOK51 host137 tags137_4).trans (boostFastOK51 host137 tags137_4).symm).trans halfNumber137_51

theorem number137_Grams9 : (symFast53 host137 tags137_3 + 0) = 43688542539096019140453052613222400 := by
  rw [add_zero]
  exact ((symFastOK53 host137 tags137_3).trans (quadFastOK53 host137 computedSymm137 tags137_3 tagOK137_3).symm).trans halfNumber137_53

theorem number137_Grams10 : (symFast54 host137 tags137_3 + 0) = 461028174102342074242457088874905600 := by
  rw [add_zero]
  exact ((symFastOK54 host137 tags137_3).trans (quadFastOK54 host137 computedSymm137 tags137_3 tagOK137_3).symm).trans halfNumber137_54

end Erdos23Certificate90H8Core
