import Erdos23Certificate90H8CoreHost090GramsMemoPureB38B51
import Erdos23Certificate90H8CoreBoost38Proof
import Erdos23Certificate90H8CoreHalf41Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreHalf47Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreHalf49Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreBoost51Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8HostPadding

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core Erdos23Enumeration

private theorem computedSymm90 : Symmetric host90 := by
  have eq : host90 = Erdos23Enumeration.matrix 8 138469651 := Erdos23Certificate90H8.padded_eq 138469651 padding90 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number90_Grams0 : (treeFast38 host90 tags90_4 + 0) = -158240268393852752762360278961203200 := by
  rw [add_zero]
  exact ((treeFastOK38 host90 tags90_4).trans (boostFastOK38 host90 tags90_4).symm).trans halfNumber90_38

theorem number90_Grams1 : (treeFast41 host90 tags90_4 + 0) = -932720738881494606413303181268500480 := by
  rw [add_zero]
  exact ((treeFastOK41 host90 tags90_4).trans (halfFastOK41 host90 tags90_4).symm).trans halfNumber90_41

theorem number90_Grams2 : (symFast44 host90 tags90_2 + 0) = -93917876064741834980936549135155200 := by
  rw [add_zero]
  exact ((symFastOK44 host90 tags90_2).trans (quadFastOK44 host90 computedSymm90 tags90_2 tagOK90_2).symm).trans halfNumber90_44

theorem number90_Grams3 : (treeFast46 host90 tags90_4 + 0) = 349819334811842311798822969484820480 := by
  rw [add_zero]
  exact ((treeFastOK46 host90 tags90_4).trans (halfFastOK46 host90 tags90_4).symm).trans halfNumber90_46

theorem number90_Grams4 : (treeFast47 host90 tags90_4 + 0) = 37838915683440370245426468635320320 := by
  rw [add_zero]
  exact ((treeFastOK47 host90 tags90_4).trans (halfFastOK47 host90 tags90_4).symm).trans halfNumber90_47

theorem number90_Grams5 : (symFast48 host90 tags90_3 + 0) = -75623543035599186289335849773875200 := by
  rw [add_zero]
  exact ((symFastOK48 host90 tags90_3).trans (quadFastOK48 host90 computedSymm90 tags90_3 tagOK90_3).symm).trans halfNumber90_48

theorem number90_Grams6 : (treeFast49 host90 tags90_4 + 0) = -109668885772223600820972394879979520 := by
  rw [add_zero]
  exact ((treeFastOK49 host90 tags90_4).trans (halfFastOK49 host90 tags90_4).symm).trans halfNumber90_49

theorem number90_Grams7 : (treeFast50 host90 tags90_4 + 0) = -833985762836086264714399298105487360 := by
  rw [add_zero]
  exact ((treeFastOK50 host90 tags90_4).trans (halfFastOK50 host90 tags90_4).symm).trans halfNumber90_50

theorem number90_Grams8 : (treeFast51 host90 tags90_4 + 0) = -61219891989185388998349404017966080 := by
  rw [add_zero]
  exact ((treeFastOK51 host90 tags90_4).trans (boostFastOK51 host90 tags90_4).symm).trans halfNumber90_51

theorem number90_Grams9 : (symFast53 host90 tags90_3 + 0) = 53991150066282172374135361582387200 := by
  rw [add_zero]
  exact ((symFastOK53 host90 tags90_3).trans (quadFastOK53 host90 computedSymm90 tags90_3 tagOK90_3).symm).trans halfNumber90_53

theorem number90_Grams10 : (symFast54 host90 tags90_3 + 0) = 207397983702705624332657266950144000 := by
  rw [add_zero]
  exact ((symFastOK54 host90 tags90_3).trans (quadFastOK54 host90 computedSymm90 tags90_3 tagOK90_3).symm).trans halfNumber90_54

end Erdos23Certificate90H8Core
