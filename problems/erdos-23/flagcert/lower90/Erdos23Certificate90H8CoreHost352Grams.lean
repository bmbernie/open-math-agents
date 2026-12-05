import Erdos23Certificate90H8CoreHost352GramsMixedPure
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

private theorem computedSymm352 : Symmetric host352 := by
  have eq : host352 = Erdos23Enumeration.matrix 8 9651 := Erdos23Certificate90H8.padded_eq 9651 padding352 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number352_Grams0 : (treeFast38 host352 tags352_4 + 0) = -739252332541457576938253646805155840 := by
  rw [add_zero]
  exact ((treeFastOK38 host352 tags352_4).trans (halfFastOK38 host352 tags352_4).symm).trans halfNumber352_38

theorem number352_Grams1 : (treeFast41 host352 tags352_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host352 tags352_4).trans (halfFastOK41 host352 tags352_4).symm).trans halfNumber352_41

theorem number352_Grams2 : (symFast44 host352 tags352_2 + 0) = 31406811834755969101404095466700800 := by
  rw [add_zero]
  exact ((symFastOK44 host352 tags352_2).trans (quadFastOK44 host352 computedSymm352 tags352_2 tagOK352_2).symm).trans halfNumber352_44

theorem number352_Grams3 : (treeFast46 host352 tags352_4 + 0) = 1666630671780618262911684330438082560 := by
  rw [add_zero]
  exact ((treeFastOK46 host352 tags352_4).trans (halfFastOK46 host352 tags352_4).symm).trans halfNumber352_46

theorem number352_Grams4 : (treeFast47 host352 tags352_4 + 0) = 331547651442128168281826761971056640 := by
  rw [add_zero]
  exact ((treeFastOK47 host352 tags352_4).trans (halfFastOK47 host352 tags352_4).symm).trans halfNumber352_47

theorem number352_Grams5 : (symFast48 host352 tags352_3 + 0) = -21258764961890156019742581997977600 := by
  rw [add_zero]
  exact ((symFastOK48 host352 tags352_3).trans (quadFastOK48 host352 computedSymm352 tags352_3 tagOK352_3).symm).trans halfNumber352_48

theorem number352_Grams6 : (treeFast49 host352 tags352_4 + 0) = -3177274416502689176202170521105121280 := by
  rw [add_zero]
  exact ((treeFastOK49 host352 tags352_4).trans (halfFastOK49 host352 tags352_4).symm).trans halfNumber352_49

theorem number352_Grams7 : (treeFast50 host352 tags352_4 + 0) = 204328605339874090514956447091589120 := by
  rw [add_zero]
  exact ((treeFastOK50 host352 tags352_4).trans (halfFastOK50 host352 tags352_4).symm).trans halfNumber352_50

theorem number352_Grams8 : (treeFast51 host352 tags352_4 + 0) = -11860333474840321773683886494330880 := by
  rw [add_zero]
  exact ((treeFastOK51 host352 tags352_4).trans (halfFastOK51 host352 tags352_4).symm).trans halfNumber352_51

theorem number352_Grams9 : (symFast53 host352 tags352_3 + 0) = 363819848729387952384445781552025600 := by
  rw [add_zero]
  exact ((symFastOK53 host352 tags352_3).trans (quadFastOK53 host352 computedSymm352 tags352_3 tagOK352_3).symm).trans halfNumber352_53

theorem number352_Grams10 : (symFast54 host352 tags352_3 + 0) = 969632721370183654113280795489075200 := by
  rw [add_zero]
  exact ((symFastOK54 host352 tags352_3).trans (quadFastOK54 host352 computedSymm352 tags352_3 tagOK352_3).symm).trans halfNumber352_54

end Erdos23Certificate90H8Core
