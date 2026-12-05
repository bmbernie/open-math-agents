import Erdos23Certificate90H8CoreHost331GramsMemoPureB38B41B47B49B510
import Erdos23Certificate90H8CoreHost331GramsMemoPureB38B41B47B49B511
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

private theorem computedSymm331 : Symmetric host331 := by
  have eq : host331 = Erdos23Enumeration.matrix 8 134257075 := Erdos23Certificate90H8.padded_eq 134257075 padding331 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number331_Grams0 : (treeFast38 host331 tags331_4 + 0) = 1695617503913333692407145316974940160 := by
  rw [add_zero]
  exact ((treeFastOK38 host331 tags331_4).trans (boostFastOK38 host331 tags331_4).symm).trans halfNumber331_38

theorem number331_Grams1 : (treeFast41 host331 tags331_4 + 0) = 796792294689873064192846626186424320 := by
  rw [add_zero]
  exact ((treeFastOK41 host331 tags331_4).trans (boostFastOK41 host331 tags331_4).symm).trans halfNumber331_41

theorem number331_Grams2 : (symFast44 host331 tags331_2 + 0) = -6224731926168984039416383723929600 := by
  rw [add_zero]
  exact ((symFastOK44 host331 tags331_2).trans (quadFastOK44 host331 computedSymm331 tags331_2 tagOK331_2).symm).trans halfNumber331_44

theorem number331_Grams3 : (treeFast46 host331 tags331_4 + 0) = 388516522650679951946193168991825920 := by
  rw [add_zero]
  exact ((treeFastOK46 host331 tags331_4).trans (halfFastOK46 host331 tags331_4).symm).trans halfNumber331_46

theorem number331_Grams4 : (treeFast47 host331 tags331_4 + 0) = 32919790959591573703125142818938880 := by
  rw [add_zero]
  exact ((treeFastOK47 host331 tags331_4).trans (boostFastOK47 host331 tags331_4).symm).trans halfNumber331_47

theorem number331_Grams5 : (symFast48 host331 tags331_3 + 0) = -4878177350820866811913100204390400 := by
  rw [add_zero]
  exact ((symFastOK48 host331 tags331_3).trans (quadFastOK48 host331 computedSymm331 tags331_3 tagOK331_3).symm).trans halfNumber331_48

theorem number331_Grams6 : (treeFast49 host331 tags331_4 + 0) = -302845106141759930551927166993448960 := by
  rw [add_zero]
  exact ((treeFastOK49 host331 tags331_4).trans (boostFastOK49 host331 tags331_4).symm).trans halfNumber331_49

theorem number331_Grams7 : (treeFast50 host331 tags331_4 + 0) = -1301327776689904932863375424892354560 := by
  rw [add_zero]
  exact ((treeFastOK50 host331 tags331_4).trans (halfFastOK50 host331 tags331_4).symm).trans halfNumber331_50

theorem number331_Grams8 : (treeFast51 host331 tags331_4 + 0) = -212803363002494189617419406609244160 := by
  rw [add_zero]
  exact ((treeFastOK51 host331 tags331_4).trans (boostFastOK51 host331 tags331_4).symm).trans halfNumber331_51

theorem number331_Grams9 : (symFast53 host331 tags331_3 + 0) = -105995562587822072132906364589363200 := by
  rw [add_zero]
  exact ((symFastOK53 host331 tags331_3).trans (quadFastOK53 host331 computedSymm331 tags331_3 tagOK331_3).symm).trans halfNumber331_53

theorem number331_Grams10 : (symFast54 host331 tags331_3 + 0) = 218799871088865599720030886140313600 := by
  rw [add_zero]
  exact ((symFastOK54 host331 tags331_3).trans (quadFastOK54 host331 computedSymm331 tags331_3 tagOK331_3).symm).trans halfNumber331_54

end Erdos23Certificate90H8Core
