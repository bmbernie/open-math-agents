import Erdos23Certificate90H8CoreHost071GramsMixedPure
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

private theorem computedSymm71 : Symmetric host71 := by
  have eq : host71 = Erdos23Enumeration.matrix 8 19 := Erdos23Certificate90H8.padded_eq 19 padding71 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number71_Grams0 : (treeFast38 host71 tags71_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host71 tags71_4).trans (halfFastOK38 host71 tags71_4).symm).trans halfNumber71_38

theorem number71_Grams1 : (treeFast41 host71 tags71_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host71 tags71_4).trans (halfFastOK41 host71 tags71_4).symm).trans halfNumber71_41

theorem number71_Grams2 : (symFast44 host71 tags71_2 + 0) = -14361278193727104052444148799897600 := by
  rw [add_zero]
  exact ((symFastOK44 host71 tags71_2).trans (quadFastOK44 host71 computedSymm71 tags71_2 tagOK71_2).symm).trans halfNumber71_44

theorem number71_Grams3 : (treeFast46 host71 tags71_4 + 0) = -2126027897372630218982739774219878400 := by
  rw [add_zero]
  exact ((treeFastOK46 host71 tags71_4).trans (halfFastOK46 host71 tags71_4).symm).trans halfNumber71_46

theorem number71_Grams4 : (treeFast47 host71 tags71_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK47 host71 tags71_4).trans (halfFastOK47 host71 tags71_4).symm).trans halfNumber71_47

theorem number71_Grams5 : (symFast48 host71 tags71_3 + 0) = 15061573199844497312324054444851200 := by
  rw [add_zero]
  exact ((symFastOK48 host71 tags71_3).trans (quadFastOK48 host71 computedSymm71 tags71_3 tagOK71_3).symm).trans halfNumber71_48

theorem number71_Grams6 : (treeFast49 host71 tags71_4 + 0) = -12321446196861999170329711042429378560 := by
  rw [add_zero]
  exact ((treeFastOK49 host71 tags71_4).trans (halfFastOK49 host71 tags71_4).symm).trans halfNumber71_49

theorem number71_Grams7 : (treeFast50 host71 tags71_4 + 0) = 474835363668921251692403416487116800 := by
  rw [add_zero]
  exact ((treeFastOK50 host71 tags71_4).trans (halfFastOK50 host71 tags71_4).symm).trans halfNumber71_50

theorem number71_Grams8 : (treeFast51 host71 tags71_4 + 0) = -650919331892091397019428294859243520 := by
  rw [add_zero]
  exact ((treeFastOK51 host71 tags71_4).trans (halfFastOK51 host71 tags71_4).symm).trans halfNumber71_51

theorem number71_Grams9 : (symFast53 host71 tags71_3 + 0) = -147807027415145540397890720495001600 := by
  rw [add_zero]
  exact ((symFastOK53 host71 tags71_3).trans (quadFastOK53 host71 computedSymm71 tags71_3 tagOK71_3).symm).trans halfNumber71_53

theorem number71_Grams10 : (symFast54 host71 tags71_3 + 0) = 198732860107472170566909016827494400 := by
  rw [add_zero]
  exact ((symFastOK54 host71 tags71_3).trans (quadFastOK54 host71 computedSymm71 tags71_3 tagOK71_3).symm).trans halfNumber71_54

end Erdos23Certificate90H8Core
