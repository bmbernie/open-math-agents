import Erdos23Certificate90H8CoreHost370GramsHalfPure
import Erdos23Certificate90H8CoreHalf38Proof
import Erdos23Certificate90H8CoreHalf41Proof
import Erdos23Certificate90H8CoreHalf44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreHalf47Proof
import Erdos23Certificate90H8CoreHalf48Proof
import Erdos23Certificate90H8CoreHalf49Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreHalf51Proof
import Erdos23Certificate90H8CoreHalf53Proof
import Erdos23Certificate90H8CoreHalf54Proof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem number370_Grams0 : (treeFast38 host370 tags370_4 + 0) = 488988745811240991221871512643317760 := by
  rw [add_zero]
  exact ((treeFastOK38 host370 tags370_4).trans (halfFastOK38 host370 tags370_4).symm).trans halfNumber370_38

theorem number370_Grams1 : (treeFast41 host370 tags370_4 + 0) = -244172205973431323761753614009507840 := by
  rw [add_zero]
  exact ((treeFastOK41 host370 tags370_4).trans (halfFastOK41 host370 tags370_4).symm).trans halfNumber370_41

theorem number370_Grams2 : (symFast44 host370 tags370_2 + 0) = 11408348292723592888807451905228800 := by
  rw [add_zero]
  exact ((symFastOK44 host370 tags370_2).trans (halfFastOK44 host370 tags370_2).symm).trans halfNumber370_44

theorem number370_Grams3 : (treeFast46 host370 tags370_4 + 0) = -87419685461969821721364834858270720 := by
  rw [add_zero]
  exact ((treeFastOK46 host370 tags370_4).trans (halfFastOK46 host370 tags370_4).symm).trans halfNumber370_46

theorem number370_Grams4 : (treeFast47 host370 tags370_4 + 0) = 2918560892648243183251621450629120 := by
  rw [add_zero]
  exact ((treeFastOK47 host370 tags370_4).trans (halfFastOK47 host370 tags370_4).symm).trans halfNumber370_47

theorem number370_Grams5 : (symFast48 host370 tags370_3 + 0) = -693520003135200613420729116463104000 := by
  rw [add_zero]
  exact ((symFastOK48 host370 tags370_3).trans (halfFastOK48 host370 tags370_3).symm).trans halfNumber370_48

theorem number370_Grams6 : (treeFast49 host370 tags370_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK49 host370 tags370_4).trans (halfFastOK49 host370 tags370_4).symm).trans halfNumber370_49

theorem number370_Grams7 : (treeFast50 host370 tags370_4 + 0) = 1736264221782383590197505529550151680 := by
  rw [add_zero]
  exact ((treeFastOK50 host370 tags370_4).trans (halfFastOK50 host370 tags370_4).symm).trans halfNumber370_50

theorem number370_Grams8 : (treeFast51 host370 tags370_4 + 0) = -83042534694119107050631195483852800 := by
  rw [add_zero]
  exact ((treeFastOK51 host370 tags370_4).trans (halfFastOK51 host370 tags370_4).symm).trans halfNumber370_51

theorem number370_Grams9 : (symFast53 host370 tags370_3 + 0) = 34287201146768902294712599000166400 := by
  rw [add_zero]
  exact ((symFastOK53 host370 tags370_3).trans (halfFastOK53 host370 tags370_3).symm).trans halfNumber370_53

theorem number370_Grams10 : (symFast54 host370 tags370_3 + 0) = -216888739342155449811632086902374400 := by
  rw [add_zero]
  exact ((symFastOK54 host370 tags370_3).trans (halfFastOK54 host370 tags370_3).symm).trans halfNumber370_54

end Erdos23Certificate90H8Core
