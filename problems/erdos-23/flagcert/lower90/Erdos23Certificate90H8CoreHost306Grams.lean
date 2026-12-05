import Erdos23Certificate90H8CoreHost306GramsMixedPure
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

private theorem computedSymm306 : Symmetric host306 := by
  have eq : host306 = Erdos23Enumeration.matrix 8 16844211 := Erdos23Certificate90H8.padded_eq 16844211 padding306 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number306_Grams0 : (treeFast38 host306 tags306_4 + 0) = -178627338620862392675173027020318720 := by
  rw [add_zero]
  exact ((treeFastOK38 host306 tags306_4).trans (halfFastOK38 host306 tags306_4).symm).trans halfNumber306_38

theorem number306_Grams1 : (treeFast41 host306 tags306_4 + 0) = -69177380838971182603907263384688640 := by
  rw [add_zero]
  exact ((treeFastOK41 host306 tags306_4).trans (halfFastOK41 host306 tags306_4).symm).trans halfNumber306_41

theorem number306_Grams2 : (symFast44 host306 tags306_2 + 0) = 85224378163866866735303380053196800 := by
  rw [add_zero]
  exact ((symFastOK44 host306 tags306_2).trans (quadFastOK44 host306 computedSymm306 tags306_2 tagOK306_2).symm).trans halfNumber306_44

theorem number306_Grams3 : (treeFast46 host306 tags306_4 + 0) = -62534996204595323245561305667215360 := by
  rw [add_zero]
  exact ((treeFastOK46 host306 tags306_4).trans (halfFastOK46 host306 tags306_4).symm).trans halfNumber306_46

theorem number306_Grams4 : (treeFast47 host306 tags306_4 + 0) = 43696766095382021622832190811217920 := by
  rw [add_zero]
  exact ((treeFastOK47 host306 tags306_4).trans (halfFastOK47 host306 tags306_4).symm).trans halfNumber306_47

theorem number306_Grams5 : (symFast48 host306 tags306_3 + 0) = 204632821482658572252175680183091200 := by
  rw [add_zero]
  exact ((symFastOK48 host306 tags306_3).trans (quadFastOK48 host306 computedSymm306 tags306_3 tagOK306_3).symm).trans halfNumber306_48

theorem number306_Grams6 : (treeFast49 host306 tags306_4 + 0) = 156692077795675900317378463654625280 := by
  rw [add_zero]
  exact ((treeFastOK49 host306 tags306_4).trans (halfFastOK49 host306 tags306_4).symm).trans halfNumber306_49

theorem number306_Grams7 : (treeFast50 host306 tags306_4 + 0) = 13380652975556400349088438048378880 := by
  rw [add_zero]
  exact ((treeFastOK50 host306 tags306_4).trans (halfFastOK50 host306 tags306_4).symm).trans halfNumber306_50

theorem number306_Grams8 : (treeFast51 host306 tags306_4 + 0) = 186130380480439608868284351221068800 := by
  rw [add_zero]
  exact ((treeFastOK51 host306 tags306_4).trans (halfFastOK51 host306 tags306_4).symm).trans halfNumber306_51

theorem number306_Grams9 : (symFast53 host306 tags306_3 + 0) = 1669460649545257643798777494425600 := by
  rw [add_zero]
  exact ((symFastOK53 host306 tags306_3).trans (quadFastOK53 host306 computedSymm306 tags306_3 tagOK306_3).symm).trans halfNumber306_53

theorem number306_Grams10 : (symFast54 host306 tags306_3 + 0) = -114180640588091579991602828024217600 := by
  rw [add_zero]
  exact ((symFastOK54 host306 tags306_3).trans (quadFastOK54 host306 computedSymm306 tags306_3 tagOK306_3).symm).trans halfNumber306_54

end Erdos23Certificate90H8Core
