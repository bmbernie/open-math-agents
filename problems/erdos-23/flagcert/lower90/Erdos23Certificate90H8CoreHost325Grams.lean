import Erdos23Certificate90H8CoreHost325GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm325 : Symmetric host325 := by
  have eq : host325 = Erdos23Enumeration.matrix 8 6579 := Erdos23Certificate90H8.padded_eq 6579 padding325 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number325_Grams0 : (treeFast38 host325 tags325_4 + 0) = 2972001275739767372163305209787842560 := by
  rw [add_zero]
  exact ((treeFastOK38 host325 tags325_4).trans (boostFastOK38 host325 tags325_4).symm).trans halfNumber325_38

theorem number325_Grams1 : (treeFast41 host325 tags325_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host325 tags325_4).trans (boostFastOK41 host325 tags325_4).symm).trans halfNumber325_41

theorem number325_Grams2 : (symFast44 host325 tags325_2 + 0) = -14578042117411436367039142625280000 := by
  rw [add_zero]
  exact ((symFastOK44 host325 tags325_2).trans (quadFastOK44 host325 computedSymm325 tags325_2 tagOK325_2).symm).trans halfNumber325_44

theorem number325_Grams3 : (treeFast46 host325 tags325_4 + 0) = 1361759022955792953142420820820295680 := by
  rw [add_zero]
  exact ((treeFastOK46 host325 tags325_4).trans (halfFastOK46 host325 tags325_4).symm).trans halfNumber325_46

theorem number325_Grams4 : (treeFast47 host325 tags325_4 + 0) = -359161575953263784168675230679040000 := by
  rw [add_zero]
  exact ((treeFastOK47 host325 tags325_4).trans (boostFastOK47 host325 tags325_4).symm).trans halfNumber325_47

theorem number325_Grams5 : (symFast48 host325 tags325_3 + 0) = 0 := by
  rw [add_zero]
  exact ((symFastOK48 host325 tags325_3).trans (quadFastOK48 host325 computedSymm325 tags325_3 tagOK325_3).symm).trans halfNumber325_48

theorem number325_Grams6 : (treeFast49 host325 tags325_4 + 0) = -1007451587492684490820543309637222400 := by
  rw [add_zero]
  exact ((treeFastOK49 host325 tags325_4).trans (boostFastOK49 host325 tags325_4).symm).trans halfNumber325_49

theorem number325_Grams7 : (treeFast50 host325 tags325_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK50 host325 tags325_4).trans (halfFastOK50 host325 tags325_4).symm).trans halfNumber325_50

theorem number325_Grams8 : (treeFast51 host325 tags325_4 + 0) = 949467087463827485841828214830059520 := by
  rw [add_zero]
  exact ((treeFastOK51 host325 tags325_4).trans (boostFastOK51 host325 tags325_4).symm).trans halfNumber325_51

theorem number325_Grams9 : (symFast53 host325 tags325_3 + 0) = 539784596025764849790580551902208000 := by
  rw [add_zero]
  exact ((symFastOK53 host325 tags325_3).trans (quadFastOK53 host325 computedSymm325 tags325_3 tagOK325_3).symm).trans halfNumber325_53

theorem number325_Grams10 : (symFast54 host325 tags325_3 + 0) = 1063385921286715080563977909174272000 := by
  rw [add_zero]
  exact ((symFastOK54 host325 tags325_3).trans (quadFastOK54 host325 computedSymm325 tags325_3 tagOK325_3).symm).trans halfNumber325_54

end Erdos23Certificate90H8Core
