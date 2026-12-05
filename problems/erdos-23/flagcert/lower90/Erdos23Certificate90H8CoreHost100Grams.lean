import Erdos23Certificate90H8CoreHost100GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm100 : Symmetric host100 := by
  have eq : host100 = Erdos23Enumeration.matrix 8 38166803 := Erdos23Certificate90H8.padded_eq 38166803 padding100 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number100_Grams0 : (treeFast38 host100 tags100_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host100 tags100_4).trans (boostFastOK38 host100 tags100_4).symm).trans halfNumber100_38

theorem number100_Grams1 : (treeFast41 host100 tags100_4 + 0) = 326093788163867837274386719227740160 := by
  rw [add_zero]
  exact ((treeFastOK41 host100 tags100_4).trans (boostFastOK41 host100 tags100_4).symm).trans halfNumber100_41

theorem number100_Grams2 : (symFast44 host100 tags100_2 + 0) = -9611714610163606316412875695718400 := by
  rw [add_zero]
  exact ((symFastOK44 host100 tags100_2).trans (quadFastOK44 host100 computedSymm100 tags100_2 tagOK100_2).symm).trans halfNumber100_44

theorem number100_Grams3 : (treeFast46 host100 tags100_4 + 0) = -222400107150714188709538471745863680 := by
  rw [add_zero]
  exact ((treeFastOK46 host100 tags100_4).trans (halfFastOK46 host100 tags100_4).symm).trans halfNumber100_46

theorem number100_Grams4 : (treeFast47 host100 tags100_4 + 0) = 841218901132258566287452221814456320 := by
  rw [add_zero]
  exact ((treeFastOK47 host100 tags100_4).trans (boostFastOK47 host100 tags100_4).symm).trans halfNumber100_47

theorem number100_Grams5 : (symFast48 host100 tags100_3 + 0) = -24162158710801812136051999453593600 := by
  rw [add_zero]
  exact ((symFastOK48 host100 tags100_3).trans (quadFastOK48 host100 computedSymm100 tags100_3 tagOK100_3).symm).trans halfNumber100_48

theorem number100_Grams6 : (treeFast49 host100 tags100_4 + 0) = -1545861678531643575668594184050442240 := by
  rw [add_zero]
  exact ((treeFastOK49 host100 tags100_4).trans (boostFastOK49 host100 tags100_4).symm).trans halfNumber100_49

theorem number100_Grams7 : (treeFast50 host100 tags100_4 + 0) = 391617474831113568318678153413099520 := by
  rw [add_zero]
  exact ((treeFastOK50 host100 tags100_4).trans (halfFastOK50 host100 tags100_4).symm).trans halfNumber100_50

theorem number100_Grams8 : (treeFast51 host100 tags100_4 + 0) = 61866776613585482334409281630842880 := by
  rw [add_zero]
  exact ((treeFastOK51 host100 tags100_4).trans (boostFastOK51 host100 tags100_4).symm).trans halfNumber100_51

theorem number100_Grams9 : (symFast53 host100 tags100_3 + 0) = -212781500981395970971698838597017600 := by
  rw [add_zero]
  exact ((symFastOK53 host100 tags100_3).trans (quadFastOK53 host100 computedSymm100 tags100_3 tagOK100_3).symm).trans halfNumber100_53

theorem number100_Grams10 : (symFast54 host100 tags100_3 + 0) = 156970010950074746863980596291174400 := by
  rw [add_zero]
  exact ((symFastOK54 host100 tags100_3).trans (quadFastOK54 host100 computedSymm100 tags100_3 tagOK100_3).symm).trans halfNumber100_54

end Erdos23Certificate90H8Core
