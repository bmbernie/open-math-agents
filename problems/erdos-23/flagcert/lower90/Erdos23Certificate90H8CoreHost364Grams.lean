import Erdos23Certificate90H8CoreHost364GramsMixedPure0
import Erdos23Certificate90H8CoreHost364GramsMixedPure1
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

private theorem computedSymm364 : Symmetric host364 := by
  have eq : host364 = Erdos23Enumeration.matrix 8 134751667 := Erdos23Certificate90H8.padded_eq 134751667 padding364 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number364_Grams0 : (treeFast38 host364 tags364_4 + 0) = -577025427215244353646802834751569920 := by
  rw [add_zero]
  exact ((treeFastOK38 host364 tags364_4).trans (halfFastOK38 host364 tags364_4).symm).trans halfNumber364_38

theorem number364_Grams1 : (treeFast41 host364 tags364_4 + 0) = 432572244171958612062871172545351680 := by
  rw [add_zero]
  exact ((treeFastOK41 host364 tags364_4).trans (halfFastOK41 host364 tags364_4).symm).trans halfNumber364_41

theorem number364_Grams2 : (symFast44 host364 tags364_2 + 0) = 59333841744158049573880861374873600 := by
  rw [add_zero]
  exact ((symFastOK44 host364 tags364_2).trans (quadFastOK44 host364 computedSymm364 tags364_2 tagOK364_2).symm).trans halfNumber364_44

theorem number364_Grams3 : (treeFast46 host364 tags364_4 + 0) = 37960255969684997203320188586946560 := by
  rw [add_zero]
  exact ((treeFastOK46 host364 tags364_4).trans (halfFastOK46 host364 tags364_4).symm).trans halfNumber364_46

theorem number364_Grams4 : (treeFast47 host364 tags364_4 + 0) = -24145428020279239842124599332659200 := by
  rw [add_zero]
  exact ((treeFastOK47 host364 tags364_4).trans (halfFastOK47 host364 tags364_4).symm).trans halfNumber364_47

theorem number364_Grams5 : (symFast48 host364 tags364_3 + 0) = 82285697068644117252673393431091200 := by
  rw [add_zero]
  exact ((symFastOK48 host364 tags364_3).trans (quadFastOK48 host364 computedSymm364 tags364_3 tagOK364_3).symm).trans halfNumber364_48

theorem number364_Grams6 : (treeFast49 host364 tags364_4 + 0) = -261306949716649093410361424112906240 := by
  rw [add_zero]
  exact ((treeFastOK49 host364 tags364_4).trans (halfFastOK49 host364 tags364_4).symm).trans halfNumber364_49

theorem number364_Grams7 : (treeFast50 host364 tags364_4 + 0) = -284793971729612172782710522044579840 := by
  rw [add_zero]
  exact ((treeFastOK50 host364 tags364_4).trans (halfFastOK50 host364 tags364_4).symm).trans halfNumber364_50

theorem number364_Grams8 : (treeFast51 host364 tags364_4 + 0) = -40818055785259921293679032240706560 := by
  rw [add_zero]
  exact ((treeFastOK51 host364 tags364_4).trans (halfFastOK51 host364 tags364_4).symm).trans halfNumber364_51

theorem number364_Grams9 : (symFast53 host364 tags364_3 + 0) = -90437887356816260034063616215859200 := by
  rw [add_zero]
  exact ((symFastOK53 host364 tags364_3).trans (quadFastOK53 host364 computedSymm364 tags364_3 tagOK364_3).symm).trans halfNumber364_53

theorem number364_Grams10 : (symFast54 host364 tags364_3 + 0) = 61945048101025446824077392170188800 := by
  rw [add_zero]
  exact ((symFastOK54 host364 tags364_3).trans (quadFastOK54 host364 computedSymm364 tags364_3 tagOK364_3).symm).trans halfNumber364_54

end Erdos23Certificate90H8Core
