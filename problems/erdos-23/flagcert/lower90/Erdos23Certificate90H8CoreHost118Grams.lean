import Erdos23Certificate90H8CoreHost118GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm118 : Symmetric host118 := by
  have eq : host118 = Erdos23Enumeration.matrix 8 4228883 := Erdos23Certificate90H8.padded_eq 4228883 padding118 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number118_Grams0 : (treeFast38 host118 tags118_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host118 tags118_4).trans (boostFastOK38 host118 tags118_4).symm).trans halfNumber118_38

theorem number118_Grams1 : (treeFast41 host118 tags118_4 + 0) = -36627095370781934482762485972449280 := by
  rw [add_zero]
  exact ((treeFastOK41 host118 tags118_4).trans (boostFastOK41 host118 tags118_4).symm).trans halfNumber118_41

theorem number118_Grams2 : (symFast44 host118 tags118_2 + 0) = -10878650217521315150196759360307200 := by
  rw [add_zero]
  exact ((symFastOK44 host118 tags118_2).trans (quadFastOK44 host118 computedSymm118 tags118_2 tagOK118_2).symm).trans halfNumber118_44

theorem number118_Grams3 : (treeFast46 host118 tags118_4 + 0) = 285012333567522483731239616289054720 := by
  rw [add_zero]
  exact ((treeFastOK46 host118 tags118_4).trans (halfFastOK46 host118 tags118_4).symm).trans halfNumber118_46

theorem number118_Grams4 : (treeFast47 host118 tags118_4 + 0) = 23771431616286654665002907171696640 := by
  rw [add_zero]
  exact ((treeFastOK47 host118 tags118_4).trans (boostFastOK47 host118 tags118_4).symm).trans halfNumber118_47

theorem number118_Grams5 : (symFast48 host118 tags118_3 + 0) = -14603444215726317150708115113830400 := by
  rw [add_zero]
  exact ((symFastOK48 host118 tags118_3).trans (quadFastOK48 host118 computedSymm118 tags118_3 tagOK118_3).symm).trans halfNumber118_48

theorem number118_Grams6 : (treeFast49 host118 tags118_4 + 0) = 87639758757986902756407857306050560 := by
  rw [add_zero]
  exact ((treeFastOK49 host118 tags118_4).trans (boostFastOK49 host118 tags118_4).symm).trans halfNumber118_49

theorem number118_Grams7 : (treeFast50 host118 tags118_4 + 0) = -419792217962953215457248948692213760 := by
  rw [add_zero]
  exact ((treeFastOK50 host118 tags118_4).trans (halfFastOK50 host118 tags118_4).symm).trans halfNumber118_50

theorem number118_Grams8 : (treeFast51 host118 tags118_4 + 0) = -17437843099194838864115831866844160 := by
  rw [add_zero]
  exact ((treeFastOK51 host118 tags118_4).trans (boostFastOK51 host118 tags118_4).symm).trans halfNumber118_51

theorem number118_Grams9 : (symFast53 host118 tags118_3 + 0) = -32705852948594166102756725683814400 := by
  rw [add_zero]
  exact ((symFastOK53 host118 tags118_3).trans (quadFastOK53 host118 computedSymm118 tags118_3 tagOK118_3).symm).trans halfNumber118_53

theorem number118_Grams10 : (symFast54 host118 tags118_3 + 0) = -25200538506341339053330209035059200 := by
  rw [add_zero]
  exact ((symFastOK54 host118 tags118_3).trans (quadFastOK54 host118 computedSymm118 tags118_3 tagOK118_3).symm).trans halfNumber118_54

end Erdos23Certificate90H8Core
