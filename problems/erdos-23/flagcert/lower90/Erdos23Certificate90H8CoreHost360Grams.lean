import Erdos23Certificate90H8CoreHost360GramsMixedPure0
import Erdos23Certificate90H8CoreHost360GramsMixedPure1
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

private theorem computedSymm360 : Symmetric host360 := by
  have eq : host360 = Erdos23Enumeration.matrix 8 134260147 := Erdos23Certificate90H8.padded_eq 134260147 padding360 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number360_Grams0 : (treeFast38 host360 tags360_4 + 0) = -261387389955692257912211361753231360 := by
  rw [add_zero]
  exact ((treeFastOK38 host360 tags360_4).trans (halfFastOK38 host360 tags360_4).symm).trans halfNumber360_38

theorem number360_Grams1 : (treeFast41 host360 tags360_4 + 0) = 577265055833799361638303061059901440 := by
  rw [add_zero]
  exact ((treeFastOK41 host360 tags360_4).trans (halfFastOK41 host360 tags360_4).symm).trans halfNumber360_41

theorem number360_Grams2 : (symFast44 host360 tags360_2 + 0) = 12139945149471920839510808341708800 := by
  rw [add_zero]
  exact ((symFastOK44 host360 tags360_2).trans (quadFastOK44 host360 computedSymm360 tags360_2 tagOK360_2).symm).trans halfNumber360_44

theorem number360_Grams3 : (treeFast46 host360 tags360_4 + 0) = 872944352195229045158773237939998720 := by
  rw [add_zero]
  exact ((treeFastOK46 host360 tags360_4).trans (halfFastOK46 host360 tags360_4).symm).trans halfNumber360_46

theorem number360_Grams4 : (treeFast47 host360 tags360_4 + 0) = 149742108837736201128628327050240000 := by
  rw [add_zero]
  exact ((treeFastOK47 host360 tags360_4).trans (halfFastOK47 host360 tags360_4).symm).trans halfNumber360_47

theorem number360_Grams5 : (symFast48 host360 tags360_3 + 0) = -105058929435436323019448708841216000 := by
  rw [add_zero]
  exact ((symFastOK48 host360 tags360_3).trans (quadFastOK48 host360 computedSymm360 tags360_3 tagOK360_3).symm).trans halfNumber360_48

theorem number360_Grams6 : (treeFast49 host360 tags360_4 + 0) = 376318965896743340566923269389516800 := by
  rw [add_zero]
  exact ((treeFastOK49 host360 tags360_4).trans (halfFastOK49 host360 tags360_4).symm).trans halfNumber360_49

theorem number360_Grams7 : (treeFast50 host360 tags360_4 + 0) = 309560036923249019540975159743242240 := by
  rw [add_zero]
  exact ((treeFastOK50 host360 tags360_4).trans (halfFastOK50 host360 tags360_4).symm).trans halfNumber360_50

theorem number360_Grams8 : (treeFast51 host360 tags360_4 + 0) = -3111799032876546915063511743697920 := by
  rw [add_zero]
  exact ((treeFastOK51 host360 tags360_4).trans (halfFastOK51 host360 tags360_4).symm).trans halfNumber360_51

theorem number360_Grams9 : (symFast53 host360 tags360_3 + 0) = 7069569974005930639489337706086400 := by
  rw [add_zero]
  exact ((symFastOK53 host360 tags360_3).trans (quadFastOK53 host360 computedSymm360 tags360_3 tagOK360_3).symm).trans halfNumber360_53

theorem number360_Grams10 : (symFast54 host360 tags360_3 + 0) = -460300632193847122165937119091097600 := by
  rw [add_zero]
  exact ((symFastOK54 host360 tags360_3).trans (quadFastOK54 host360 computedSymm360 tags360_3 tagOK360_3).symm).trans halfNumber360_54

end Erdos23Certificate90H8Core
