import Erdos23Certificate90H8CoreHost114GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm114 : Symmetric host114 := by
  have eq : host114 = Erdos23Enumeration.matrix 8 68158227 := Erdos23Certificate90H8.padded_eq 68158227 padding114 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number114_Grams0 : (treeFast38 host114 tags114_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host114 tags114_4).trans (boostFastOK38 host114 tags114_4).symm).trans halfNumber114_38

theorem number114_Grams1 : (treeFast41 host114 tags114_4 + 0) = -249812617126321671569709238965657600 := by
  rw [add_zero]
  exact ((treeFastOK41 host114 tags114_4).trans (boostFastOK41 host114 tags114_4).symm).trans halfNumber114_41

theorem number114_Grams2 : (symFast44 host114 tags114_2 + 0) = -108173295167816044880519766073344000 := by
  rw [add_zero]
  exact ((symFastOK44 host114 tags114_2).trans (quadFastOK44 host114 computedSymm114 tags114_2 tagOK114_2).symm).trans halfNumber114_44

theorem number114_Grams3 : (treeFast46 host114 tags114_4 + 0) = -2594669085963149763443713393354444800 := by
  rw [add_zero]
  exact ((treeFastOK46 host114 tags114_4).trans (halfFastOK46 host114 tags114_4).symm).trans halfNumber114_46

theorem number114_Grams4 : (treeFast47 host114 tags114_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK47 host114 tags114_4).trans (boostFastOK47 host114 tags114_4).symm).trans halfNumber114_47

theorem number114_Grams5 : (symFast48 host114 tags114_3 + 0) = -320058430496695567886886156953088000 := by
  rw [add_zero]
  exact ((symFastOK48 host114 tags114_3).trans (quadFastOK48 host114 computedSymm114 tags114_3 tagOK114_3).symm).trans halfNumber114_48

theorem number114_Grams6 : (treeFast49 host114 tags114_4 + 0) = -2361958861111604228147612844726374400 := by
  rw [add_zero]
  exact ((treeFastOK49 host114 tags114_4).trans (boostFastOK49 host114 tags114_4).symm).trans halfNumber114_49

theorem number114_Grams7 : (treeFast50 host114 tags114_4 + 0) = -364830392581235839482219937822003200 := by
  rw [add_zero]
  exact ((treeFastOK50 host114 tags114_4).trans (halfFastOK50 host114 tags114_4).symm).trans halfNumber114_50

theorem number114_Grams8 : (treeFast51 host114 tags114_4 + 0) = -75528572480905299852728747997235200 := by
  rw [add_zero]
  exact ((treeFastOK51 host114 tags114_4).trans (boostFastOK51 host114 tags114_4).symm).trans halfNumber114_51

theorem number114_Grams9 : (symFast53 host114 tags114_3 + 0) = -48676824112723791557860695969792000 := by
  rw [add_zero]
  exact ((symFastOK53 host114 tags114_3).trans (quadFastOK53 host114 computedSymm114 tags114_3 tagOK114_3).symm).trans halfNumber114_53

theorem number114_Grams10 : (symFast54 host114 tags114_3 + 0) = 350773942269904077281821751992320000 := by
  rw [add_zero]
  exact ((symFastOK54 host114 tags114_3).trans (quadFastOK54 host114 computedSymm114 tags114_3 tagOK114_3).symm).trans halfNumber114_54

end Erdos23Certificate90H8Core
