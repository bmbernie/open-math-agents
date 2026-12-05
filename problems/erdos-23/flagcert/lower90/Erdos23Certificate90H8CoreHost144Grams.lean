import Erdos23Certificate90H8CoreHost144GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm144 : Symmetric host144 := by
  have eq : host144 = Erdos23Enumeration.matrix 8 134224659 := Erdos23Certificate90H8.padded_eq 134224659 padding144 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number144_Grams0 : (treeFast38 host144 tags144_4 + 0) = -586926814118124695897800639627223040 := by
  rw [add_zero]
  exact ((treeFastOK38 host144 tags144_4).trans (boostFastOK38 host144 tags144_4).symm).trans halfNumber144_38

theorem number144_Grams1 : (treeFast41 host144 tags144_4 + 0) = -1290284943178648402945594294085099520 := by
  rw [add_zero]
  exact ((treeFastOK41 host144 tags144_4).trans (boostFastOK41 host144 tags144_4).symm).trans halfNumber144_41

theorem number144_Grams2 : (symFast44 host144 tags144_2 + 0) = -43274151087766254891213411867033600 := by
  rw [add_zero]
  exact ((symFastOK44 host144 tags144_2).trans (quadFastOK44 host144 computedSymm144 tags144_2 tagOK144_2).symm).trans halfNumber144_44

theorem number144_Grams3 : (treeFast46 host144 tags144_4 + 0) = -142210836539317064681815958849617920 := by
  rw [add_zero]
  exact ((treeFastOK46 host144 tags144_4).trans (halfFastOK46 host144 tags144_4).symm).trans halfNumber144_46

theorem number144_Grams4 : (treeFast47 host144 tags144_4 + 0) = -278576038732569354704215167379906560 := by
  rw [add_zero]
  exact ((treeFastOK47 host144 tags144_4).trans (boostFastOK47 host144 tags144_4).symm).trans halfNumber144_47

theorem number144_Grams5 : (symFast48 host144 tags144_3 + 0) = -96787341260843488686014582896128000 := by
  rw [add_zero]
  exact ((symFastOK48 host144 tags144_3).trans (quadFastOK48 host144 computedSymm144 tags144_3 tagOK144_3).symm).trans halfNumber144_48

theorem number144_Grams6 : (treeFast49 host144 tags144_4 + 0) = -145196432680251219309256876404019200 := by
  rw [add_zero]
  exact ((treeFastOK49 host144 tags144_4).trans (boostFastOK49 host144 tags144_4).symm).trans halfNumber144_49

theorem number144_Grams7 : (treeFast50 host144 tags144_4 + 0) = 372787035173838716083798740340838400 := by
  rw [add_zero]
  exact ((treeFastOK50 host144 tags144_4).trans (halfFastOK50 host144 tags144_4).symm).trans halfNumber144_50

theorem number144_Grams8 : (treeFast51 host144 tags144_4 + 0) = -240530115020922179159524481299722240 := by
  rw [add_zero]
  exact ((treeFastOK51 host144 tags144_4).trans (boostFastOK51 host144 tags144_4).symm).trans halfNumber144_51

theorem number144_Grams9 : (symFast53 host144 tags144_3 + 0) = 92760451510727400096988555271884800 := by
  rw [add_zero]
  exact ((symFastOK53 host144 tags144_3).trans (quadFastOK53 host144 computedSymm144 tags144_3 tagOK144_3).symm).trans halfNumber144_53

theorem number144_Grams10 : (symFast54 host144 tags144_3 + 0) = -342455426531436708683087005414195200 := by
  rw [add_zero]
  exact ((symFastOK54 host144 tags144_3).trans (quadFastOK54 host144 computedSymm144 tags144_3 tagOK144_3).symm).trans halfNumber144_54

end Erdos23Certificate90H8Core
