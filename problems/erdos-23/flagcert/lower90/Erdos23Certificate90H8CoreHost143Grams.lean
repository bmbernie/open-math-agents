import Erdos23Certificate90H8CoreHost143GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm143 : Symmetric host143 := by
  have eq : host143 = Erdos23Enumeration.matrix 8 6931 := Erdos23Certificate90H8.padded_eq 6931 padding143 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number143_Grams0 : (treeFast38 host143 tags143_4 + 0) = -533367482341652712377743747861094400 := by
  rw [add_zero]
  exact ((treeFastOK38 host143 tags143_4).trans (boostFastOK38 host143 tags143_4).symm).trans halfNumber143_38

theorem number143_Grams1 : (treeFast41 host143 tags143_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host143 tags143_4).trans (boostFastOK41 host143 tags143_4).symm).trans halfNumber143_41

theorem number143_Grams2 : (symFast44 host143 tags143_2 + 0) = -43274151087766254891213411867033600 := by
  rw [add_zero]
  exact ((symFastOK44 host143 tags143_2).trans (quadFastOK44 host143 computedSymm143 tags143_2 tagOK143_2).symm).trans halfNumber143_44

theorem number143_Grams3 : (treeFast46 host143 tags143_4 + 0) = 245234634206635488425566611118694400 := by
  rw [add_zero]
  exact ((treeFastOK46 host143 tags143_4).trans (halfFastOK46 host143 tags143_4).symm).trans halfNumber143_46

theorem number143_Grams4 : (treeFast47 host143 tags143_4 + 0) = 56170118413726120422560333689651200 := by
  rw [add_zero]
  exact ((treeFastOK47 host143 tags143_4).trans (boostFastOK47 host143 tags143_4).symm).trans halfNumber143_47

theorem number143_Grams5 : (symFast48 host143 tags143_3 + 0) = -96787341260843488686014582896128000 := by
  rw [add_zero]
  exact ((symFastOK48 host143 tags143_3).trans (quadFastOK48 host143 computedSymm143 tags143_3 tagOK143_3).symm).trans halfNumber143_48

theorem number143_Grams6 : (treeFast49 host143 tags143_4 + 0) = -53663377368427736181899855093268480 := by
  rw [add_zero]
  exact ((treeFastOK49 host143 tags143_4).trans (boostFastOK49 host143 tags143_4).symm).trans halfNumber143_49

theorem number143_Grams7 : (treeFast50 host143 tags143_4 + 0) = 222195197852850888409244219261706240 := by
  rw [add_zero]
  exact ((treeFastOK50 host143 tags143_4).trans (halfFastOK50 host143 tags143_4).symm).trans halfNumber143_50

theorem number143_Grams8 : (treeFast51 host143 tags143_4 + 0) = 128589310235838223393084261555384320 := by
  rw [add_zero]
  exact ((treeFastOK51 host143 tags143_4).trans (boostFastOK51 host143 tags143_4).symm).trans halfNumber143_51

theorem number143_Grams9 : (symFast53 host143 tags143_3 + 0) = 206223359066105591945781298796544000 := by
  rw [add_zero]
  exact ((symFastOK53 host143 tags143_3).trans (quadFastOK53 host143 computedSymm143 tags143_3 tagOK143_3).symm).trans halfNumber143_53

theorem number143_Grams10 : (symFast54 host143 tags143_3 + 0) = 454789084570134461618711671259136000 := by
  rw [add_zero]
  exact ((symFastOK54 host143 tags143_3).trans (quadFastOK54 host143 computedSymm143 tags143_3 tagOK143_3).symm).trans halfNumber143_54

end Erdos23Certificate90H8Core
