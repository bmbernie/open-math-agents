import Erdos23Certificate90H8CoreHost326GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm326 : Symmetric host326 := by
  have eq : host326 = Erdos23Enumeration.matrix 8 134224307 := Erdos23Certificate90H8.padded_eq 134224307 padding326 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number326_Grams0 : (treeFast38 host326 tags326_4 + 0) = 2524238994179653541479167512623349760 := by
  rw [add_zero]
  exact ((treeFastOK38 host326 tags326_4).trans (boostFastOK38 host326 tags326_4).symm).trans halfNumber326_38

theorem number326_Grams1 : (treeFast41 host326 tags326_4 + 0) = 920815443235370089418504377806028800 := by
  rw [add_zero]
  exact ((treeFastOK41 host326 tags326_4).trans (boostFastOK41 host326 tags326_4).symm).trans halfNumber326_41

theorem number326_Grams2 : (symFast44 host326 tags326_2 + 0) = -14578042117411436367039142625280000 := by
  rw [add_zero]
  exact ((symFastOK44 host326 tags326_2).trans (quadFastOK44 host326 computedSymm326 tags326_2 tagOK326_2).symm).trans halfNumber326_44

theorem number326_Grams3 : (treeFast46 host326 tags326_4 + 0) = -5950785756873800945514223255480565760 := by
  rw [add_zero]
  exact ((treeFastOK46 host326 tags326_4).trans (halfFastOK46 host326 tags326_4).symm).trans halfNumber326_46

theorem number326_Grams4 : (treeFast47 host326 tags326_4 + 0) = 680393723377291475544170601140551680 := by
  rw [add_zero]
  exact ((treeFastOK47 host326 tags326_4).trans (boostFastOK47 host326 tags326_4).symm).trans halfNumber326_47

theorem number326_Grams5 : (symFast48 host326 tags326_3 + 0) = 0 := by
  rw [add_zero]
  exact ((symFastOK48 host326 tags326_3).trans (quadFastOK48 host326 computedSymm326 tags326_3 tagOK326_3).symm).trans halfNumber326_48

theorem number326_Grams6 : (treeFast49 host326 tags326_4 + 0) = 1323812847518788912598281761672929280 := by
  rw [add_zero]
  exact ((treeFastOK49 host326 tags326_4).trans (boostFastOK49 host326 tags326_4).symm).trans halfNumber326_49

theorem number326_Grams7 : (treeFast50 host326 tags326_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK50 host326 tags326_4).trans (halfFastOK50 host326 tags326_4).symm).trans halfNumber326_50

theorem number326_Grams8 : (treeFast51 host326 tags326_4 + 0) = -785830114687863339588337567871938560 := by
  rw [add_zero]
  exact ((treeFastOK51 host326 tags326_4).trans (boostFastOK51 host326 tags326_4).symm).trans halfNumber326_51

theorem number326_Grams9 : (symFast53 host326 tags326_3 + 0) = 251552676395874968987777552832307200 := by
  rw [add_zero]
  exact ((symFastOK53 host326 tags326_3).trans (quadFastOK53 host326 computedSymm326 tags326_3 tagOK326_3).symm).trans halfNumber326_53

theorem number326_Grams10 : (symFast54 host326 tags326_3 + 0) = -895532594167884704658943529248358400 := by
  rw [add_zero]
  exact ((symFastOK54 host326 tags326_3).trans (quadFastOK54 host326 computedSymm326 tags326_3 tagOK326_3).symm).trans halfNumber326_54

end Erdos23Certificate90H8Core
