import Erdos23Certificate90H8CoreHost335GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm335 : Symmetric host335 := by
  have eq : host335 = Erdos23Enumeration.matrix 8 134289843 := Erdos23Certificate90H8.padded_eq 134289843 padding335 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number335_Grams0 : (treeFast38 host335 tags335_4 + 0) = -887180081081764655805005026788618240 := by
  rw [add_zero]
  exact ((treeFastOK38 host335 tags335_4).trans (boostFastOK38 host335 tags335_4).symm).trans halfNumber335_38

theorem number335_Grams1 : (treeFast41 host335 tags335_4 + 0) = -272292557265579862696372374642278400 := by
  rw [add_zero]
  exact ((treeFastOK41 host335 tags335_4).trans (boostFastOK41 host335 tags335_4).symm).trans halfNumber335_41

theorem number335_Grams2 : (symFast44 host335 tags335_2 + 0) = 2957724675507603535383530844979200 := by
  rw [add_zero]
  exact ((symFastOK44 host335 tags335_2).trans (quadFastOK44 host335 computedSymm335 tags335_2 tagOK335_2).symm).trans halfNumber335_44

theorem number335_Grams3 : (treeFast46 host335 tags335_4 + 0) = -949190618534487037933889878456320000 := by
  rw [add_zero]
  exact ((treeFastOK46 host335 tags335_4).trans (halfFastOK46 host335 tags335_4).symm).trans halfNumber335_46

theorem number335_Grams4 : (treeFast47 host335 tags335_4 + 0) = 301291550698431660521589418689699840 := by
  rw [add_zero]
  exact ((treeFastOK47 host335 tags335_4).trans (boostFastOK47 host335 tags335_4).symm).trans halfNumber335_47

theorem number335_Grams5 : (symFast48 host335 tags335_3 + 0) = 16956073551727032564032196197068800 := by
  rw [add_zero]
  exact ((symFastOK48 host335 tags335_3).trans (quadFastOK48 host335 computedSymm335 tags335_3 tagOK335_3).symm).trans halfNumber335_48

theorem number335_Grams6 : (treeFast49 host335 tags335_4 + 0) = -154088886404645735578870966313656320 := by
  rw [add_zero]
  exact ((treeFastOK49 host335 tags335_4).trans (boostFastOK49 host335 tags335_4).symm).trans halfNumber335_49

theorem number335_Grams7 : (treeFast50 host335 tags335_4 + 0) = -1286788328791615817775089102005862400 := by
  rw [add_zero]
  exact ((treeFastOK50 host335 tags335_4).trans (halfFastOK50 host335 tags335_4).symm).trans halfNumber335_50

theorem number335_Grams8 : (treeFast51 host335 tags335_4 + 0) = 42326271341581827626453881994158080 := by
  rw [add_zero]
  exact ((treeFastOK51 host335 tags335_4).trans (boostFastOK51 host335 tags335_4).symm).trans halfNumber335_51

theorem number335_Grams9 : (symFast53 host335 tags335_3 + 0) = 615670873942003641322158794711961600 := by
  rw [add_zero]
  exact ((symFastOK53 host335 tags335_3).trans (quadFastOK53 host335 computedSymm335 tags335_3 tagOK335_3).symm).trans halfNumber335_53

theorem number335_Grams10 : (symFast54 host335 tags335_3 + 0) = -592418124339886581132766511451340800 := by
  rw [add_zero]
  exact ((symFastOK54 host335 tags335_3).trans (quadFastOK54 host335 computedSymm335 tags335_3 tagOK335_3).symm).trans halfNumber335_54

end Erdos23Certificate90H8Core
