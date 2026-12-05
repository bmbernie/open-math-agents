import Erdos23Certificate90H8CoreHost307GramsMixedPure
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

private theorem computedSymm307 : Symmetric host307 := by
  have eq : host307 = Erdos23Enumeration.matrix 8 67175859 := Erdos23Certificate90H8.padded_eq 67175859 padding307 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number307_Grams0 : (treeFast38 host307 tags307_4 + 0) = 254228533902909084885043984662343680 := by
  rw [add_zero]
  exact ((treeFastOK38 host307 tags307_4).trans (halfFastOK38 host307 tags307_4).symm).trans halfNumber307_38

theorem number307_Grams1 : (treeFast41 host307 tags307_4 + 0) = -254666079641929970165728969499627520 := by
  rw [add_zero]
  exact ((treeFastOK41 host307 tags307_4).trans (halfFastOK41 host307 tags307_4).symm).trans halfNumber307_41

theorem number307_Grams2 : (symFast44 host307 tags307_2 + 0) = 10525618993365982469312692464844800 := by
  rw [add_zero]
  exact ((symFastOK44 host307 tags307_2).trans (quadFastOK44 host307 computedSymm307 tags307_2 tagOK307_2).symm).trans halfNumber307_44

theorem number307_Grams3 : (treeFast46 host307 tags307_4 + 0) = 99935272230884776795162170437591040 := by
  rw [add_zero]
  exact ((treeFastOK46 host307 tags307_4).trans (halfFastOK46 host307 tags307_4).symm).trans halfNumber307_46

theorem number307_Grams4 : (treeFast47 host307 tags307_4 + 0) = -432268709432311448913515716772382720 := by
  rw [add_zero]
  exact ((treeFastOK47 host307 tags307_4).trans (halfFastOK47 host307 tags307_4).symm).trans halfNumber307_47

theorem number307_Grams5 : (symFast48 host307 tags307_3 + 0) = 9257413640182066154020811320627200 := by
  rw [add_zero]
  exact ((symFastOK48 host307 tags307_3).trans (quadFastOK48 host307 computedSymm307 tags307_3 tagOK307_3).symm).trans halfNumber307_48

theorem number307_Grams6 : (treeFast49 host307 tags307_4 + 0) = 429401804855786892703003949086740480 := by
  rw [add_zero]
  exact ((treeFastOK49 host307 tags307_4).trans (halfFastOK49 host307 tags307_4).symm).trans halfNumber307_49

theorem number307_Grams7 : (treeFast50 host307 tags307_4 + 0) = 25058172669704362255719797238804480 := by
  rw [add_zero]
  exact ((treeFastOK50 host307 tags307_4).trans (halfFastOK50 host307 tags307_4).symm).trans halfNumber307_50

theorem number307_Grams8 : (treeFast51 host307 tags307_4 + 0) = 111021580325593914193073889374791680 := by
  rw [add_zero]
  exact ((treeFastOK51 host307 tags307_4).trans (halfFastOK51 host307 tags307_4).symm).trans halfNumber307_51

theorem number307_Grams9 : (symFast53 host307 tags307_3 + 0) = -150027573107302931026331333368934400 := by
  rw [add_zero]
  exact ((symFastOK53 host307 tags307_3).trans (quadFastOK53 host307 computedSymm307 tags307_3 tagOK307_3).symm).trans halfNumber307_53

theorem number307_Grams10 : (symFast54 host307 tags307_3 + 0) = 67664835605097481145413183429017600 := by
  rw [add_zero]
  exact ((symFastOK54 host307 tags307_3).trans (quadFastOK54 host307 computedSymm307 tags307_3 tagOK307_3).symm).trans halfNumber307_54

end Erdos23Certificate90H8Core
