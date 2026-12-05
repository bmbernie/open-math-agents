import Erdos23Certificate90H8CoreHost338GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm338 : Symmetric host338 := by
  have eq : host338 = Erdos23Enumeration.matrix 8 4397491 := Erdos23Certificate90H8.padded_eq 4397491 padding338 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number338_Grams0 : (treeFast38 host338 tags338_4 + 0) = 3382655614041055036612970471159808000 := by
  rw [add_zero]
  exact ((treeFastOK38 host338 tags338_4).trans (boostFastOK38 host338 tags338_4).symm).trans halfNumber338_38

theorem number338_Grams1 : (treeFast41 host338 tags338_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host338 tags338_4).trans (boostFastOK41 host338 tags338_4).symm).trans halfNumber338_41

theorem number338_Grams2 : (symFast44 host338 tags338_2 + 0) = 641521441906922296533336348672000000 := by
  rw [add_zero]
  exact ((symFastOK44 host338 tags338_2).trans (quadFastOK44 host338 computedSymm338 tags338_2 tagOK338_2).symm).trans halfNumber338_44

theorem number338_Grams3 : (treeFast46 host338 tags338_4 + 0) = 516821949712403652658816109150208000 := by
  rw [add_zero]
  exact ((treeFastOK46 host338 tags338_4).trans (halfFastOK46 host338 tags338_4).symm).trans halfNumber338_46

theorem number338_Grams4 : (treeFast47 host338 tags338_4 + 0) = -2458585853586073805604276044711116800 := by
  rw [add_zero]
  exact ((treeFastOK47 host338 tags338_4).trans (boostFastOK47 host338 tags338_4).symm).trans halfNumber338_47

theorem number338_Grams5 : (symFast48 host338 tags338_3 + 0) = 180333060989360599864289852789760000 := by
  rw [add_zero]
  exact ((symFastOK48 host338 tags338_3).trans (quadFastOK48 host338 computedSymm338 tags338_3 tagOK338_3).symm).trans halfNumber338_48

theorem number338_Grams6 : (treeFast49 host338 tags338_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK49 host338 tags338_4).trans (boostFastOK49 host338 tags338_4).symm).trans halfNumber338_49

theorem number338_Grams7 : (treeFast50 host338 tags338_4 + 0) = 3651073846951606930248350337368064000 := by
  rw [add_zero]
  exact ((treeFastOK50 host338 tags338_4).trans (halfFastOK50 host338 tags338_4).symm).trans halfNumber338_50

theorem number338_Grams8 : (treeFast51 host338 tags338_4 + 0) = 1770715871518608228504221005287628800 := by
  rw [add_zero]
  exact ((treeFastOK51 host338 tags338_4).trans (boostFastOK51 host338 tags338_4).symm).trans halfNumber338_51

theorem number338_Grams9 : (symFast53 host338 tags338_3 + 0) = -333550366305229628980600077923328000 := by
  rw [add_zero]
  exact ((symFastOK53 host338 tags338_3).trans (quadFastOK53 host338 computedSymm338 tags338_3 tagOK338_3).symm).trans halfNumber338_53

theorem number338_Grams10 : (symFast54 host338 tags338_3 + 0) = 265918834132282933024836472012800000 := by
  rw [add_zero]
  exact ((symFastOK54 host338 tags338_3).trans (quadFastOK54 host338 computedSymm338 tags338_3 tagOK338_3).symm).trans halfNumber338_54

end Erdos23Certificate90H8Core
