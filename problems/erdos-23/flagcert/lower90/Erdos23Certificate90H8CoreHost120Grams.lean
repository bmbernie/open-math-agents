import Erdos23Certificate90H8CoreHost120GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm120 : Symmetric host120 := by
  have eq : host120 = Erdos23Enumeration.matrix 8 67143443 := Erdos23Certificate90H8.padded_eq 67143443 padding120 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number120_Grams0 : (treeFast38 host120 tags120_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host120 tags120_4).trans (boostFastOK38 host120 tags120_4).symm).trans halfNumber120_38

theorem number120_Grams1 : (treeFast41 host120 tags120_4 + 0) = -675097540230193796744258542164357120 := by
  rw [add_zero]
  exact ((treeFastOK41 host120 tags120_4).trans (boostFastOK41 host120 tags120_4).symm).trans halfNumber120_41

theorem number120_Grams2 : (symFast44 host120 tags120_2 + 0) = -69193711955784798823142311310131200 := by
  rw [add_zero]
  exact ((symFastOK44 host120 tags120_2).trans (quadFastOK44 host120 computedSymm120 tags120_2 tagOK120_2).symm).trans halfNumber120_44

theorem number120_Grams3 : (treeFast46 host120 tags120_4 + 0) = 624064094297779251959809490918338560 := by
  rw [add_zero]
  exact ((treeFastOK46 host120 tags120_4).trans (halfFastOK46 host120 tags120_4).symm).trans halfNumber120_46

theorem number120_Grams4 : (treeFast47 host120 tags120_4 + 0) = -46511561564293015495583874376704000 := by
  rw [add_zero]
  exact ((treeFastOK47 host120 tags120_4).trans (boostFastOK47 host120 tags120_4).symm).trans halfNumber120_47

theorem number120_Grams5 : (symFast48 host120 tags120_3 + 0) = -37919362079115183695237105215334400 := by
  rw [add_zero]
  exact ((symFastOK48 host120 tags120_3).trans (quadFastOK48 host120 computedSymm120 tags120_3 tagOK120_3).symm).trans halfNumber120_48

theorem number120_Grams6 : (treeFast49 host120 tags120_4 + 0) = -21926401612366249030802968403251200 := by
  rw [add_zero]
  exact ((treeFastOK49 host120 tags120_4).trans (boostFastOK49 host120 tags120_4).symm).trans halfNumber120_49

theorem number120_Grams7 : (treeFast50 host120 tags120_4 + 0) = 446392222043287166640448419820584960 := by
  rw [add_zero]
  exact ((treeFastOK50 host120 tags120_4).trans (halfFastOK50 host120 tags120_4).symm).trans halfNumber120_50

theorem number120_Grams8 : (treeFast51 host120 tags120_4 + 0) = 14038875681083483239948994957045760 := by
  rw [add_zero]
  exact ((treeFastOK51 host120 tags120_4).trans (boostFastOK51 host120 tags120_4).symm).trans halfNumber120_51

theorem number120_Grams9 : (symFast53 host120 tags120_3 + 0) = -27982760726710398573495650014156800 := by
  rw [add_zero]
  exact ((symFastOK53 host120 tags120_3).trans (quadFastOK53 host120 computedSymm120 tags120_3 tagOK120_3).symm).trans halfNumber120_53

theorem number120_Grams10 : (symFast54 host120 tags120_3 + 0) = 160897905776572952794596974577254400 := by
  rw [add_zero]
  exact ((symFastOK54 host120 tags120_3).trans (quadFastOK54 host120 computedSymm120 tags120_3 tagOK120_3).symm).trans halfNumber120_54

end Erdos23Certificate90H8Core
