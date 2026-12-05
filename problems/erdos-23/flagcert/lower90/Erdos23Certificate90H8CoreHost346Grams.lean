import Erdos23Certificate90H8CoreHost346GramsMemoPureB38B41B47B51
import Erdos23Certificate90H8CoreBoost38Proof
import Erdos23Certificate90H8CoreBoost41Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreBoost47Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreHalf49Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreBoost51Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8HostPadding

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core Erdos23Enumeration

private theorem computedSymm346 : Symmetric host346 := by
  have eq : host346 = Erdos23Enumeration.matrix 8 35953075 := Erdos23Certificate90H8.padded_eq 35953075 padding346 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number346_Grams0 : (treeFast38 host346 tags346_4 + 0) = 556400828802501758875097528402135040 := by
  rw [add_zero]
  exact ((treeFastOK38 host346 tags346_4).trans (boostFastOK38 host346 tags346_4).symm).trans halfNumber346_38

theorem number346_Grams1 : (treeFast41 host346 tags346_4 + 0) = -79290703112350189920231692791664640 := by
  rw [add_zero]
  exact ((treeFastOK41 host346 tags346_4).trans (boostFastOK41 host346 tags346_4).symm).trans halfNumber346_41

theorem number346_Grams2 : (symFast44 host346 tags346_2 + 0) = -116998390153090310154175568638771200 := by
  rw [add_zero]
  exact ((symFastOK44 host346 tags346_2).trans (quadFastOK44 host346 computedSymm346 tags346_2 tagOK346_2).symm).trans halfNumber346_44

theorem number346_Grams3 : (treeFast46 host346 tags346_4 + 0) = -902594974079376310457133666136535040 := by
  rw [add_zero]
  exact ((treeFastOK46 host346 tags346_4).trans (halfFastOK46 host346 tags346_4).symm).trans halfNumber346_46

theorem number346_Grams4 : (treeFast47 host346 tags346_4 + 0) = 335709751162979123978685708462120960 := by
  rw [add_zero]
  exact ((treeFastOK47 host346 tags346_4).trans (boostFastOK47 host346 tags346_4).symm).trans halfNumber346_47

theorem number346_Grams5 : (symFast48 host346 tags346_3 + 0) = -347896722563997807315664708772659200 := by
  rw [add_zero]
  exact ((symFastOK48 host346 tags346_3).trans (quadFastOK48 host346 computedSymm346 tags346_3 tagOK346_3).symm).trans halfNumber346_48

theorem number346_Grams6 : (treeFast49 host346 tags346_4 + 0) = 352377217436408416263110368502661120 := by
  rw [add_zero]
  exact ((treeFastOK49 host346 tags346_4).trans (halfFastOK49 host346 tags346_4).symm).trans halfNumber346_49

theorem number346_Grams7 : (treeFast50 host346 tags346_4 + 0) = -1836795384437913987340111822414725120 := by
  rw [add_zero]
  exact ((treeFastOK50 host346 tags346_4).trans (halfFastOK50 host346 tags346_4).symm).trans halfNumber346_50

theorem number346_Grams8 : (treeFast51 host346 tags346_4 + 0) = 20354453869040627476029258742517760 := by
  rw [add_zero]
  exact ((treeFastOK51 host346 tags346_4).trans (boostFastOK51 host346 tags346_4).symm).trans halfNumber346_51

theorem number346_Grams9 : (symFast53 host346 tags346_3 + 0) = 117290376114285202637959267587993600 := by
  rw [add_zero]
  exact ((symFastOK53 host346 tags346_3).trans (quadFastOK53 host346 computedSymm346 tags346_3 tagOK346_3).symm).trans halfNumber346_53

theorem number346_Grams10 : (symFast54 host346 tags346_3 + 0) = -398130199124365138916128024313856000 := by
  rw [add_zero]
  exact ((symFastOK54 host346 tags346_3).trans (quadFastOK54 host346 computedSymm346 tags346_3 tagOK346_3).symm).trans halfNumber346_54

end Erdos23Certificate90H8Core
