import Erdos23Certificate90H8CoreHost311GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm311 : Symmetric host311 := by
  have eq : host311 = Erdos23Enumeration.matrix 8 67372467 := Erdos23Certificate90H8.padded_eq 67372467 padding311 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number311_Grams0 : (treeFast38 host311 tags311_4 + 0) = -248862191022870482027538885752709120 := by
  rw [add_zero]
  exact ((treeFastOK38 host311 tags311_4).trans (boostFastOK38 host311 tags311_4).symm).trans halfNumber311_38

theorem number311_Grams1 : (treeFast41 host311 tags311_4 + 0) = 702851308044910472098995658493921280 := by
  rw [add_zero]
  exact ((treeFastOK41 host311 tags311_4).trans (boostFastOK41 host311 tags311_4).symm).trans halfNumber311_41

theorem number311_Grams2 : (symFast44 host311 tags311_2 + 0) = 67838902340152338414979659502387200 := by
  rw [add_zero]
  exact ((symFastOK44 host311 tags311_2).trans (quadFastOK44 host311 computedSymm311 tags311_2 tagOK311_2).symm).trans halfNumber311_44

theorem number311_Grams3 : (treeFast46 host311 tags311_4 + 0) = 199106112924023638681956311507865600 := by
  rw [add_zero]
  exact ((treeFastOK46 host311 tags311_4).trans (halfFastOK46 host311 tags311_4).symm).trans halfNumber311_46

theorem number311_Grams4 : (treeFast47 host311 tags311_4 + 0) = 174749806424339451136827947605463040 := by
  rw [add_zero]
  exact ((treeFastOK47 host311 tags311_4).trans (boostFastOK47 host311 tags311_4).symm).trans halfNumber311_47

theorem number311_Grams5 : (symFast48 host311 tags311_3 + 0) = 86064647570146388632498666981632000 := by
  rw [add_zero]
  exact ((symFastOK48 host311 tags311_3).trans (quadFastOK48 host311 computedSymm311 tags311_3 tagOK311_3).symm).trans halfNumber311_48

theorem number311_Grams6 : (treeFast49 host311 tags311_4 + 0) = 340369452150165505163231242524426240 := by
  rw [add_zero]
  exact ((treeFastOK49 host311 tags311_4).trans (boostFastOK49 host311 tags311_4).symm).trans halfNumber311_49

theorem number311_Grams7 : (treeFast50 host311 tags311_4 + 0) = -1371419345751647157144058952880783360 := by
  rw [add_zero]
  exact ((treeFastOK50 host311 tags311_4).trans (halfFastOK50 host311 tags311_4).symm).trans halfNumber311_50

theorem number311_Grams8 : (treeFast51 host311 tags311_4 + 0) = 32343177231398248250752480980142080 := by
  rw [add_zero]
  exact ((treeFastOK51 host311 tags311_4).trans (boostFastOK51 host311 tags311_4).symm).trans halfNumber311_51

theorem number311_Grams9 : (symFast53 host311 tags311_3 + 0) = -8180904833445658434507759175372800 := by
  rw [add_zero]
  exact ((symFastOK53 host311 tags311_3).trans (quadFastOK53 host311 computedSymm311 tags311_3 tagOK311_3).symm).trans halfNumber311_53

theorem number311_Grams10 : (symFast54 host311 tags311_3 + 0) = -98348864704994048854760521924608000 := by
  rw [add_zero]
  exact ((symFastOK54 host311 tags311_3).trans (quadFastOK54 host311 computedSymm311 tags311_3 tagOK311_3).symm).trans halfNumber311_54

end Erdos23Certificate90H8Core
