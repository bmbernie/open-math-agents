import Erdos23Certificate90H8CoreHost082GramsMixedPure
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

private theorem computedSymm82 : Symmetric host82 := by
  have eq : host82 = Erdos23Enumeration.matrix 8 24851 := Erdos23Certificate90H8.padded_eq 24851 padding82 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number82_Grams0 : (treeFast38 host82 tags82_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host82 tags82_4).trans (halfFastOK38 host82 tags82_4).symm).trans halfNumber82_38

theorem number82_Grams1 : (treeFast41 host82 tags82_4 + 0) = 174242172781250868300562367435796480 := by
  rw [add_zero]
  exact ((treeFastOK41 host82 tags82_4).trans (halfFastOK41 host82 tags82_4).symm).trans halfNumber82_41

theorem number82_Grams2 : (symFast44 host82 tags82_2 + 0) = -137534584346953391193612777750528000 := by
  rw [add_zero]
  exact ((symFastOK44 host82 tags82_2).trans (quadFastOK44 host82 computedSymm82 tags82_2 tagOK82_2).symm).trans halfNumber82_44

theorem number82_Grams3 : (treeFast46 host82 tags82_4 + 0) = 2294085826326405780586631450563706880 := by
  rw [add_zero]
  exact ((treeFastOK46 host82 tags82_4).trans (halfFastOK46 host82 tags82_4).symm).trans halfNumber82_46

theorem number82_Grams4 : (treeFast47 host82 tags82_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK47 host82 tags82_4).trans (halfFastOK47 host82 tags82_4).symm).trans halfNumber82_47

theorem number82_Grams5 : (symFast48 host82 tags82_3 + 0) = -106191471060397646922027941014118400 := by
  rw [add_zero]
  exact ((symFastOK48 host82 tags82_3).trans (quadFastOK48 host82 computedSymm82 tags82_3 tagOK82_3).symm).trans halfNumber82_48

theorem number82_Grams6 : (treeFast49 host82 tags82_4 + 0) = 509726660984168154960817382096609280 := by
  rw [add_zero]
  exact ((treeFastOK49 host82 tags82_4).trans (halfFastOK49 host82 tags82_4).symm).trans halfNumber82_49

theorem number82_Grams7 : (treeFast50 host82 tags82_4 + 0) = -2363604197336069882991741717937274880 := by
  rw [add_zero]
  exact ((treeFastOK50 host82 tags82_4).trans (halfFastOK50 host82 tags82_4).symm).trans halfNumber82_50

theorem number82_Grams8 : (treeFast51 host82 tags82_4 + 0) = 497786766364642083785279094345338880 := by
  rw [add_zero]
  exact ((treeFastOK51 host82 tags82_4).trans (halfFastOK51 host82 tags82_4).symm).trans halfNumber82_51

theorem number82_Grams9 : (symFast53 host82 tags82_3 + 0) = 34578945855591016496457222247219200 := by
  rw [add_zero]
  exact ((symFastOK53 host82 tags82_3).trans (quadFastOK53 host82 computedSymm82 tags82_3 tagOK82_3).symm).trans halfNumber82_53

theorem number82_Grams10 : (symFast54 host82 tags82_3 + 0) = 46915089120792721765320120395366400 := by
  rw [add_zero]
  exact ((symFastOK54 host82 tags82_3).trans (quadFastOK54 host82 computedSymm82 tags82_3 tagOK82_3).symm).trans halfNumber82_54

end Erdos23Certificate90H8Core
