import Erdos23Certificate90H8CoreHost348GramsMemoPureB38B51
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

private theorem computedSymm348 : Symmetric host348 := by
  have eq : host348 = Erdos23Enumeration.matrix 8 134519219 := Erdos23Certificate90H8.padded_eq 134519219 padding348 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number348_Grams0 : (treeFast38 host348 tags348_4 + 0) = 1185301556864410205458934376255590400 := by
  rw [add_zero]
  exact ((treeFastOK38 host348 tags348_4).trans (boostFastOK38 host348 tags348_4).symm).trans halfNumber348_38

theorem number348_Grams1 : (treeFast41 host348 tags348_4 + 0) = 45996130830676476242044105475973120 := by
  rw [add_zero]
  exact ((treeFastOK41 host348 tags348_4).trans (halfFastOK41 host348 tags348_4).symm).trans halfNumber348_41

theorem number348_Grams2 : (symFast44 host348 tags348_2 + 0) = 51307300109147038598503827947520000 := by
  rw [add_zero]
  exact ((symFastOK44 host348 tags348_2).trans (quadFastOK44 host348 computedSymm348 tags348_2 tagOK348_2).symm).trans halfNumber348_44

theorem number348_Grams3 : (treeFast46 host348 tags348_4 + 0) = 840179116045243551832568618066657280 := by
  rw [add_zero]
  exact ((treeFastOK46 host348 tags348_4).trans (halfFastOK46 host348 tags348_4).symm).trans halfNumber348_46

theorem number348_Grams4 : (treeFast47 host348 tags348_4 + 0) = 392665517424505658899069412470087680 := by
  rw [add_zero]
  exact ((treeFastOK47 host348 tags348_4).trans (halfFastOK47 host348 tags348_4).symm).trans halfNumber348_47

theorem number348_Grams5 : (symFast48 host348 tags348_3 + 0) = 25352739402054168412999312305868800 := by
  rw [add_zero]
  exact ((symFastOK48 host348 tags348_3).trans (quadFastOK48 host348 computedSymm348 tags348_3 tagOK348_3).symm).trans halfNumber348_48

theorem number348_Grams6 : (treeFast49 host348 tags348_4 + 0) = 36805209109311506774090601426001920 := by
  rw [add_zero]
  exact ((treeFastOK49 host348 tags348_4).trans (halfFastOK49 host348 tags348_4).symm).trans halfNumber348_49

theorem number348_Grams7 : (treeFast50 host348 tags348_4 + 0) = 175028562046553069408311953232773120 := by
  rw [add_zero]
  exact ((treeFastOK50 host348 tags348_4).trans (halfFastOK50 host348 tags348_4).symm).trans halfNumber348_50

theorem number348_Grams8 : (treeFast51 host348 tags348_4 + 0) = 22695211937242837561696267661875200 := by
  rw [add_zero]
  exact ((treeFastOK51 host348 tags348_4).trans (boostFastOK51 host348 tags348_4).symm).trans halfNumber348_51

theorem number348_Grams9 : (symFast53 host348 tags348_3 + 0) = -352744470253054596571152709872384000 := by
  rw [add_zero]
  exact ((symFastOK53 host348 tags348_3).trans (quadFastOK53 host348 computedSymm348 tags348_3 tagOK348_3).symm).trans halfNumber348_53

theorem number348_Grams10 : (symFast54 host348 tags348_3 + 0) = 137594525554315033746401407913164800 := by
  rw [add_zero]
  exact ((symFastOK54 host348 tags348_3).trans (quadFastOK54 host348 computedSymm348 tags348_3 tagOK348_3).symm).trans halfNumber348_54

end Erdos23Certificate90H8Core
