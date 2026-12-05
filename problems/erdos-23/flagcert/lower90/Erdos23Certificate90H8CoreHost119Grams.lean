import Erdos23Certificate90H8CoreHost119GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm119 : Symmetric host119 := by
  have eq : host119 = Erdos23Enumeration.matrix 8 16811795 := Erdos23Certificate90H8.padded_eq 16811795 padding119 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number119_Grams0 : (treeFast38 host119 tags119_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host119 tags119_4).trans (boostFastOK38 host119 tags119_4).symm).trans halfNumber119_38

theorem number119_Grams1 : (treeFast41 host119 tags119_4 + 0) = 242404818872952196763909339018711040 := by
  rw [add_zero]
  exact ((treeFastOK41 host119 tags119_4).trans (boostFastOK41 host119 tags119_4).symm).trans halfNumber119_41

theorem number119_Grams2 : (symFast44 host119 tags119_2 + 0) = 231936981250556318459605947187200 := by
  rw [add_zero]
  exact ((symFastOK44 host119 tags119_2).trans (quadFastOK44 host119 computedSymm119 tags119_2 tagOK119_2).symm).trans halfNumber119_44

theorem number119_Grams3 : (treeFast46 host119 tags119_4 + 0) = 97016755603382292428915973780787200 := by
  rw [add_zero]
  exact ((treeFastOK46 host119 tags119_4).trans (halfFastOK46 host119 tags119_4).symm).trans halfNumber119_46

theorem number119_Grams4 : (treeFast47 host119 tags119_4 + 0) = 52518249599346276996607236056432640 := by
  rw [add_zero]
  exact ((treeFastOK47 host119 tags119_4).trans (boostFastOK47 host119 tags119_4).symm).trans halfNumber119_47

theorem number119_Grams5 : (symFast48 host119 tags119_3 + 0) = 20309593908589108991689728259584000 := by
  rw [add_zero]
  exact ((symFastOK48 host119 tags119_3).trans (quadFastOK48 host119 computedSymm119 tags119_3 tagOK119_3).symm).trans halfNumber119_48

theorem number119_Grams6 : (treeFast49 host119 tags119_4 + 0) = 116895656634737001490601762966138880 := by
  rw [add_zero]
  exact ((treeFastOK49 host119 tags119_4).trans (boostFastOK49 host119 tags119_4).symm).trans halfNumber119_49

theorem number119_Grams7 : (treeFast50 host119 tags119_4 + 0) = 569097187955859907643001715950981120 := by
  rw [add_zero]
  exact ((treeFastOK50 host119 tags119_4).trans (halfFastOK50 host119 tags119_4).symm).trans halfNumber119_50

theorem number119_Grams8 : (treeFast51 host119 tags119_4 + 0) = -39376434749192465091924001316628480 := by
  rw [add_zero]
  exact ((treeFastOK51 host119 tags119_4).trans (boostFastOK51 host119 tags119_4).symm).trans halfNumber119_51

theorem number119_Grams9 : (symFast53 host119 tags119_3 + 0) = 1457243188595985451351336847308800 := by
  rw [add_zero]
  exact ((symFastOK53 host119 tags119_3).trans (quadFastOK53 host119 computedSymm119 tags119_3 tagOK119_3).symm).trans halfNumber119_53

theorem number119_Grams10 : (symFast54 host119 tags119_3 + 0) = -386657352125420240815403891997081600 := by
  rw [add_zero]
  exact ((symFastOK54 host119 tags119_3).trans (quadFastOK54 host119 computedSymm119 tags119_3 tagOK119_3).symm).trans halfNumber119_54

end Erdos23Certificate90H8Core
