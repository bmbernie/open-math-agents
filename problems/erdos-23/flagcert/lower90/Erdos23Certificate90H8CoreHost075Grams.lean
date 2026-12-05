import Erdos23Certificate90H8CoreHost075GramsMixedPure
import Erdos23Certificate90H8CoreHalf38Proof
import Erdos23Certificate90H8CoreHalf41Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreHalf47Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreHalf49Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreHalf51Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8HostPadding

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core Erdos23Enumeration

private theorem computedSymm75 : Symmetric host75 := by
  have eq : host75 = Erdos23Enumeration.matrix 8 67641619 := Erdos23Certificate90H8.padded_eq 67641619 padding75 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number75_Grams0 : (treeFast38 host75 tags75_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host75 tags75_4).trans (halfFastOK38 host75 tags75_4).symm).trans halfNumber75_38

theorem number75_Grams1 : (treeFast41 host75 tags75_4 + 0) = 357664752403786691486611320997969920 := by
  rw [add_zero]
  exact ((treeFastOK41 host75 tags75_4).trans (halfFastOK41 host75 tags75_4).symm).trans halfNumber75_41

theorem number75_Grams2 : (symFast44 host75 tags75_2 + 0) = -105987601408898118742291012622745600 := by
  rw [add_zero]
  exact ((symFastOK44 host75 tags75_2).trans (quadFastOK44 host75 computedSymm75 tags75_2 tagOK75_2).symm).trans halfNumber75_44

theorem number75_Grams3 : (treeFast46 host75 tags75_4 + 0) = -319318079202143757587630573135953920 := by
  rw [add_zero]
  exact ((treeFastOK46 host75 tags75_4).trans (halfFastOK46 host75 tags75_4).symm).trans halfNumber75_46

theorem number75_Grams4 : (treeFast47 host75 tags75_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK47 host75 tags75_4).trans (halfFastOK47 host75 tags75_4).symm).trans halfNumber75_47

theorem number75_Grams5 : (symFast48 host75 tags75_3 + 0) = -136695670243048548032074678429286400 := by
  rw [add_zero]
  exact ((symFastOK48 host75 tags75_3).trans (quadFastOK48 host75 computedSymm75 tags75_3 tagOK75_3).symm).trans halfNumber75_48

theorem number75_Grams6 : (treeFast49 host75 tags75_4 + 0) = -1059723054658009432825266456748892160 := by
  rw [add_zero]
  exact ((treeFastOK49 host75 tags75_4).trans (halfFastOK49 host75 tags75_4).symm).trans halfNumber75_49

theorem number75_Grams7 : (treeFast50 host75 tags75_4 + 0) = 2237541624858029133358525299793920 := by
  rw [add_zero]
  exact ((treeFastOK50 host75 tags75_4).trans (halfFastOK50 host75 tags75_4).symm).trans halfNumber75_50

theorem number75_Grams8 : (treeFast51 host75 tags75_4 + 0) = 249862794966282318840712402913280 := by
  rw [add_zero]
  exact ((treeFastOK51 host75 tags75_4).trans (halfFastOK51 host75 tags75_4).symm).trans halfNumber75_51

theorem number75_Grams9 : (symFast53 host75 tags75_3 + 0) = 36607880847059338484748829671014400 := by
  rw [add_zero]
  exact ((symFastOK53 host75 tags75_3).trans (quadFastOK53 host75 computedSymm75 tags75_3 tagOK75_3).symm).trans halfNumber75_53

theorem number75_Grams10 : (symFast54 host75 tags75_3 + 0) = 147820334421515943802340172496896000 := by
  rw [add_zero]
  exact ((symFastOK54 host75 tags75_3).trans (quadFastOK54 host75 computedSymm75 tags75_3 tagOK75_3).symm).trans halfNumber75_54

end Erdos23Certificate90H8Core
