import Erdos23Certificate90H8CoreHost316GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm316 : Symmetric host316 := by
  have eq : host316 = Erdos23Enumeration.matrix 8 68019 := Erdos23Certificate90H8.padded_eq 68019 padding316 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number316_Grams0 : (treeFast38 host316 tags316_4 + 0) = 446862061246855037261885839232317440 := by
  rw [add_zero]
  exact ((treeFastOK38 host316 tags316_4).trans (boostFastOK38 host316 tags316_4).symm).trans halfNumber316_38

theorem number316_Grams1 : (treeFast41 host316 tags316_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host316 tags316_4).trans (boostFastOK41 host316 tags316_4).symm).trans halfNumber316_41

theorem number316_Grams2 : (symFast44 host316 tags316_2 + 0) = -80303417016513545885380038962380800 := by
  rw [add_zero]
  exact ((symFastOK44 host316 tags316_2).trans (quadFastOK44 host316 computedSymm316 tags316_2 tagOK316_2).symm).trans halfNumber316_44

theorem number316_Grams3 : (treeFast46 host316 tags316_4 + 0) = 1636935976263206472355839392823398400 := by
  rw [add_zero]
  exact ((treeFastOK46 host316 tags316_4).trans (halfFastOK46 host316 tags316_4).symm).trans halfNumber316_46

theorem number316_Grams4 : (treeFast47 host316 tags316_4 + 0) = 428534209458654541512879813166448640 := by
  rw [add_zero]
  exact ((treeFastOK47 host316 tags316_4).trans (boostFastOK47 host316 tags316_4).symm).trans halfNumber316_47

theorem number316_Grams5 : (symFast48 host316 tags316_3 + 0) = 111023010477109883972783269222963200 := by
  rw [add_zero]
  exact ((symFastOK48 host316 tags316_3).trans (quadFastOK48 host316 computedSymm316 tags316_3 tagOK316_3).symm).trans halfNumber316_48

theorem number316_Grams6 : (treeFast49 host316 tags316_4 + 0) = 88517463454469651798703836233175040 := by
  rw [add_zero]
  exact ((treeFastOK49 host316 tags316_4).trans (boostFastOK49 host316 tags316_4).symm).trans halfNumber316_49

theorem number316_Grams7 : (treeFast50 host316 tags316_4 + 0) = 687890932461412776572248808877219840 := by
  rw [add_zero]
  exact ((treeFastOK50 host316 tags316_4).trans (halfFastOK50 host316 tags316_4).symm).trans halfNumber316_50

theorem number316_Grams8 : (treeFast51 host316 tags316_4 + 0) = 254408010135752575297202712655104000 := by
  rw [add_zero]
  exact ((treeFastOK51 host316 tags316_4).trans (boostFastOK51 host316 tags316_4).symm).trans halfNumber316_51

theorem number316_Grams9 : (symFast53 host316 tags316_3 + 0) = -67095542620009199585241988145510400 := by
  rw [add_zero]
  exact ((symFastOK53 host316 tags316_3).trans (quadFastOK53 host316 computedSymm316 tags316_3 tagOK316_3).symm).trans halfNumber316_53

theorem number316_Grams10 : (symFast54 host316 tags316_3 + 0) = 367087925653245859443748101645926400 := by
  rw [add_zero]
  exact ((symFastOK54 host316 tags316_3).trans (quadFastOK54 host316 computedSymm316 tags316_3 tagOK316_3).symm).trans halfNumber316_54

end Erdos23Certificate90H8Core
