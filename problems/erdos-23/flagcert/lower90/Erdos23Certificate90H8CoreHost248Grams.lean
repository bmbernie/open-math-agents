import Erdos23Certificate90H8CoreHost248GramsMixedPure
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

private theorem computedSymm248 : Symmetric host248 := by
  have eq : host248 = Erdos23Enumeration.matrix 8 532595 := Erdos23Certificate90H8.padded_eq 532595 padding248 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number248_Grams0 : (treeFast38 host248 tags248_4 + 0) = -117675552799288336553564745502494720 := by
  rw [add_zero]
  exact ((treeFastOK38 host248 tags248_4).trans (halfFastOK38 host248 tags248_4).symm).trans halfNumber248_38

theorem number248_Grams1 : (treeFast41 host248 tags248_4 + 0) = 150402868725214963084336848810086400 := by
  rw [add_zero]
  exact ((treeFastOK41 host248 tags248_4).trans (halfFastOK41 host248 tags248_4).symm).trans halfNumber248_41

theorem number248_Grams2 : (symFast44 host248 tags248_2 + 0) = 15605015032035614230431789234585600 := by
  rw [add_zero]
  exact ((symFastOK44 host248 tags248_2).trans (quadFastOK44 host248 computedSymm248 tags248_2 tagOK248_2).symm).trans halfNumber248_44

theorem number248_Grams3 : (treeFast46 host248 tags248_4 + 0) = -340454608594127116245885591559065600 := by
  rw [add_zero]
  exact ((treeFastOK46 host248 tags248_4).trans (halfFastOK46 host248 tags248_4).symm).trans halfNumber248_46

theorem number248_Grams4 : (treeFast47 host248 tags248_4 + 0) = 8566670566318316490848272872837120 := by
  rw [add_zero]
  exact ((treeFastOK47 host248 tags248_4).trans (halfFastOK47 host248 tags248_4).symm).trans halfNumber248_47

theorem number248_Grams5 : (symFast48 host248 tags248_3 + 0) = 50828931951330504612251052749260800 := by
  rw [add_zero]
  exact ((symFastOK48 host248 tags248_3).trans (quadFastOK48 host248 computedSymm248 tags248_3 tagOK248_3).symm).trans halfNumber248_48

theorem number248_Grams6 : (treeFast49 host248 tags248_4 + 0) = 605669564232463074122498026076098560 := by
  rw [add_zero]
  exact ((treeFastOK49 host248 tags248_4).trans (halfFastOK49 host248 tags248_4).symm).trans halfNumber248_49

theorem number248_Grams7 : (treeFast50 host248 tags248_4 + 0) = 722561078315307693744476362735902720 := by
  rw [add_zero]
  exact ((treeFastOK50 host248 tags248_4).trans (halfFastOK50 host248 tags248_4).symm).trans halfNumber248_50

theorem number248_Grams8 : (treeFast51 host248 tags248_4 + 0) = -49385295123886426097695166273418240 := by
  rw [add_zero]
  exact ((treeFastOK51 host248 tags248_4).trans (halfFastOK51 host248 tags248_4).symm).trans halfNumber248_51

theorem number248_Grams9 : (symFast53 host248 tags248_3 + 0) = 63588364054061891192665831267430400 := by
  rw [add_zero]
  exact ((symFastOK53 host248 tags248_3).trans (quadFastOK53 host248 computedSymm248 tags248_3 tagOK248_3).symm).trans halfNumber248_53

theorem number248_Grams10 : (symFast54 host248 tags248_3 + 0) = 148291291307548576691880889024512000 := by
  rw [add_zero]
  exact ((symFastOK54 host248 tags248_3).trans (quadFastOK54 host248 computedSymm248 tags248_3 tagOK248_3).symm).trans halfNumber248_54

end Erdos23Certificate90H8Core
