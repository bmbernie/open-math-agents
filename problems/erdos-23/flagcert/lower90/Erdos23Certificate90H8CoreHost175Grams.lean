import Erdos23Certificate90H8CoreHost175GramsMixedPure0
import Erdos23Certificate90H8CoreHost175GramsMixedPure1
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

private theorem computedSymm175 : Symmetric host175 := by
  have eq : host175 = Erdos23Enumeration.matrix 8 33856275 := Erdos23Certificate90H8.padded_eq 33856275 padding175 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number175_Grams0 : (treeFast38 host175 tags175_4 + 0) = 226718759737151916097262122180638720 := by
  rw [add_zero]
  exact ((treeFastOK38 host175 tags175_4).trans (halfFastOK38 host175 tags175_4).symm).trans halfNumber175_38

theorem number175_Grams1 : (treeFast41 host175 tags175_4 + 0) = -536844890680451491025392204205721600 := by
  rw [add_zero]
  exact ((treeFastOK41 host175 tags175_4).trans (halfFastOK41 host175 tags175_4).symm).trans halfNumber175_41

theorem number175_Grams2 : (symFast44 host175 tags175_2 + 0) = 71123959606467430458819238492569600 := by
  rw [add_zero]
  exact ((symFastOK44 host175 tags175_2).trans (quadFastOK44 host175 computedSymm175 tags175_2 tagOK175_2).symm).trans halfNumber175_44

theorem number175_Grams3 : (treeFast46 host175 tags175_4 + 0) = 500351146309182465625690456954675200 := by
  rw [add_zero]
  exact ((treeFastOK46 host175 tags175_4).trans (halfFastOK46 host175 tags175_4).symm).trans halfNumber175_46

theorem number175_Grams4 : (treeFast47 host175 tags175_4 + 0) = 291150062528764119822450051203112960 := by
  rw [add_zero]
  exact ((treeFastOK47 host175 tags175_4).trans (halfFastOK47 host175 tags175_4).symm).trans halfNumber175_47

theorem number175_Grams5 : (symFast48 host175 tags175_3 + 0) = 24466955049436072821879539343974400 := by
  rw [add_zero]
  exact ((symFastOK48 host175 tags175_3).trans (quadFastOK48 host175 computedSymm175 tags175_3 tagOK175_3).symm).trans halfNumber175_48

theorem number175_Grams6 : (treeFast49 host175 tags175_4 + 0) = 413033102550750581086618241239080960 := by
  rw [add_zero]
  exact ((treeFastOK49 host175 tags175_4).trans (halfFastOK49 host175 tags175_4).symm).trans halfNumber175_49

theorem number175_Grams7 : (treeFast50 host175 tags175_4 + 0) = -404224510045135503512957329045463040 := by
  rw [add_zero]
  exact ((treeFastOK50 host175 tags175_4).trans (halfFastOK50 host175 tags175_4).symm).trans halfNumber175_50

theorem number175_Grams8 : (treeFast51 host175 tags175_4 + 0) = 35540551214063731581827867398609920 := by
  rw [add_zero]
  exact ((treeFastOK51 host175 tags175_4).trans (halfFastOK51 host175 tags175_4).symm).trans halfNumber175_51

theorem number175_Grams9 : (symFast53 host175 tags175_3 + 0) = 82857224071478986660418806585497600 := by
  rw [add_zero]
  exact ((symFastOK53 host175 tags175_3).trans (quadFastOK53 host175 computedSymm175 tags175_3 tagOK175_3).symm).trans halfNumber175_53

theorem number175_Grams10 : (symFast54 host175 tags175_3 + 0) = 156376813206103316611220306858803200 := by
  rw [add_zero]
  exact ((symFastOK54 host175 tags175_3).trans (quadFastOK54 host175 computedSymm175 tags175_3 tagOK175_3).symm).trans halfNumber175_54

end Erdos23Certificate90H8Core
