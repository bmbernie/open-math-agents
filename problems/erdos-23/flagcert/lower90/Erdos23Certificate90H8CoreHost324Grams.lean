import Erdos23Certificate90H8CoreHost324GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm324 : Symmetric host324 := by
  have eq : host324 = Erdos23Enumeration.matrix 8 135268787 := Erdos23Certificate90H8.padded_eq 135268787 padding324 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number324_Grams0 : (treeFast38 host324 tags324_4 + 0) = 530568950358863128244679968225771520 := by
  rw [add_zero]
  exact ((treeFastOK38 host324 tags324_4).trans (boostFastOK38 host324 tags324_4).symm).trans halfNumber324_38

theorem number324_Grams1 : (treeFast41 host324 tags324_4 + 0) = 557733708964512501585638752365373440 := by
  rw [add_zero]
  exact ((treeFastOK41 host324 tags324_4).trans (boostFastOK41 host324 tags324_4).symm).trans halfNumber324_41

theorem number324_Grams2 : (symFast44 host324 tags324_2 + 0) = -38535090183726117259473359939174400 := by
  rw [add_zero]
  exact ((symFastOK44 host324 tags324_2).trans (quadFastOK44 host324 computedSymm324 tags324_2 tagOK324_2).symm).trans halfNumber324_44

theorem number324_Grams3 : (treeFast46 host324 tags324_4 + 0) = 157874738600095214337598709899653120 := by
  rw [add_zero]
  exact ((treeFastOK46 host324 tags324_4).trans (halfFastOK46 host324 tags324_4).symm).trans halfNumber324_46

theorem number324_Grams4 : (treeFast47 host324 tags324_4 + 0) = -291270321994277116630108059913912320 := by
  rw [add_zero]
  exact ((treeFastOK47 host324 tags324_4).trans (boostFastOK47 host324 tags324_4).symm).trans halfNumber324_47

theorem number324_Grams5 : (symFast48 host324 tags324_3 + 0) = -9432516993143222507424782581094400 := by
  rw [add_zero]
  exact ((symFastOK48 host324 tags324_3).trans (quadFastOK48 host324 computedSymm324 tags324_3 tagOK324_3).symm).trans halfNumber324_48

theorem number324_Grams6 : (treeFast49 host324 tags324_4 + 0) = -129776659790287762736438544966942720 := by
  rw [add_zero]
  exact ((treeFastOK49 host324 tags324_4).trans (boostFastOK49 host324 tags324_4).symm).trans halfNumber324_49

theorem number324_Grams7 : (treeFast50 host324 tags324_4 + 0) = 724194100995381252633206906962145280 := by
  rw [add_zero]
  exact ((treeFastOK50 host324 tags324_4).trans (halfFastOK50 host324 tags324_4).symm).trans halfNumber324_50

theorem number324_Grams8 : (treeFast51 host324 tags324_4 + 0) = -62524736536012392125141085876940800 := by
  rw [add_zero]
  exact ((treeFastOK51 host324 tags324_4).trans (boostFastOK51 host324 tags324_4).symm).trans halfNumber324_51

theorem number324_Grams9 : (symFast53 host324 tags324_3 + 0) = 210463351924010998177819168252876800 := by
  rw [add_zero]
  exact ((symFastOK53 host324 tags324_3).trans (quadFastOK53 host324 computedSymm324 tags324_3 tagOK324_3).symm).trans halfNumber324_53

theorem number324_Grams10 : (symFast54 host324 tags324_3 + 0) = 91799349101856825229435312019865600 := by
  rw [add_zero]
  exact ((symFastOK54 host324 tags324_3).trans (quadFastOK54 host324 computedSymm324 tags324_3 tagOK324_3).symm).trans halfNumber324_54

end Erdos23Certificate90H8Core
