import Erdos23Certificate90H8CoreHost098GramsMemoPureB38B41B47B49B510
import Erdos23Certificate90H8CoreHost098GramsMemoPureB38B41B47B49B511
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

private theorem computedSymm98 : Symmetric host98 := by
  have eq : host98 = Erdos23Enumeration.matrix 8 25387283 := Erdos23Certificate90H8.padded_eq 25387283 padding98 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number98_Grams0 : (treeFast38 host98 tags98_4 + 0) = 77497949563113767425180575582320640 := by
  rw [add_zero]
  exact ((treeFastOK38 host98 tags98_4).trans (boostFastOK38 host98 tags98_4).symm).trans halfNumber98_38

theorem number98_Grams1 : (treeFast41 host98 tags98_4 + 0) = -430329172210995525691926587491031040 := by
  rw [add_zero]
  exact ((treeFastOK41 host98 tags98_4).trans (boostFastOK41 host98 tags98_4).symm).trans halfNumber98_41

theorem number98_Grams2 : (symFast44 host98 tags98_2 + 0) = -38167389991326015503560242855936000 := by
  rw [add_zero]
  exact ((symFastOK44 host98 tags98_2).trans (quadFastOK44 host98 computedSymm98 tags98_2 tagOK98_2).symm).trans halfNumber98_44

theorem number98_Grams3 : (treeFast46 host98 tags98_4 + 0) = -179218388159965102507822728948510720 := by
  rw [add_zero]
  exact ((treeFastOK46 host98 tags98_4).trans (halfFastOK46 host98 tags98_4).symm).trans halfNumber98_46

theorem number98_Grams4 : (treeFast47 host98 tags98_4 + 0) = -298739269973014592752908364482293760 := by
  rw [add_zero]
  exact ((treeFastOK47 host98 tags98_4).trans (boostFastOK47 host98 tags98_4).symm).trans halfNumber98_47

theorem number98_Grams5 : (symFast48 host98 tags98_3 + 0) = -56985694772520944645417903926579200 := by
  rw [add_zero]
  exact ((symFastOK48 host98 tags98_3).trans (quadFastOK48 host98 computedSymm98 tags98_3 tagOK98_3).symm).trans halfNumber98_48

theorem number98_Grams6 : (treeFast49 host98 tags98_4 + 0) = 198687196036611336489426941816401920 := by
  rw [add_zero]
  exact ((treeFastOK49 host98 tags98_4).trans (boostFastOK49 host98 tags98_4).symm).trans halfNumber98_49

theorem number98_Grams7 : (treeFast50 host98 tags98_4 + 0) = 280105939294184708837154609354915840 := by
  rw [add_zero]
  exact ((treeFastOK50 host98 tags98_4).trans (halfFastOK50 host98 tags98_4).symm).trans halfNumber98_50

theorem number98_Grams8 : (treeFast51 host98 tags98_4 + 0) = -8634067373262235435863159579924480 := by
  rw [add_zero]
  exact ((treeFastOK51 host98 tags98_4).trans (boostFastOK51 host98 tags98_4).symm).trans halfNumber98_51

theorem number98_Grams9 : (symFast53 host98 tags98_3 + 0) = 51397041900141489426708268121702400 := by
  rw [add_zero]
  exact ((symFastOK53 host98 tags98_3).trans (quadFastOK53 host98 computedSymm98 tags98_3 tagOK98_3).symm).trans halfNumber98_53

theorem number98_Grams10 : (symFast54 host98 tags98_3 + 0) = -51254589420124107510741413643878400 := by
  rw [add_zero]
  exact ((symFastOK54 host98 tags98_3).trans (quadFastOK54 host98 computedSymm98 tags98_3 tagOK98_3).symm).trans halfNumber98_54

end Erdos23Certificate90H8Core
