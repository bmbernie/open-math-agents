import Erdos23Certificate90H8CoreHost078GramsMixedPure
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

private theorem computedSymm78 : Symmetric host78 := by
  have eq : host78 = Erdos23Enumeration.matrix 8 1581331 := Erdos23Certificate90H8.padded_eq 1581331 padding78 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number78_Grams0 : (treeFast38 host78 tags78_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host78 tags78_4).trans (halfFastOK38 host78 tags78_4).symm).trans halfNumber78_38

theorem number78_Grams1 : (treeFast41 host78 tags78_4 + 0) = 1472710383264595846075295273599150080 := by
  rw [add_zero]
  exact ((treeFastOK41 host78 tags78_4).trans (halfFastOK41 host78 tags78_4).symm).trans halfNumber78_41

theorem number78_Grams2 : (symFast44 host78 tags78_2 + 0) = -160457015071445623059214907375616000 := by
  rw [add_zero]
  exact ((symFastOK44 host78 tags78_2).trans (quadFastOK44 host78 computedSymm78 tags78_2 tagOK78_2).symm).trans halfNumber78_44

theorem number78_Grams3 : (treeFast46 host78 tags78_4 + 0) = -2255940650691508003908787522520432640 := by
  rw [add_zero]
  exact ((treeFastOK46 host78 tags78_4).trans (halfFastOK46 host78 tags78_4).symm).trans halfNumber78_46

theorem number78_Grams4 : (treeFast47 host78 tags78_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK47 host78 tags78_4).trans (halfFastOK47 host78 tags78_4).symm).trans halfNumber78_47

theorem number78_Grams5 : (symFast48 host78 tags78_3 + 0) = -222351097583417929768941101616844800 := by
  rw [add_zero]
  exact ((symFastOK48 host78 tags78_3).trans (quadFastOK48 host78 computedSymm78 tags78_3 tagOK78_3).symm).trans halfNumber78_48

theorem number78_Grams6 : (treeFast49 host78 tags78_4 + 0) = -2631843092929087224557714659945512960 := by
  rw [add_zero]
  exact ((treeFastOK49 host78 tags78_4).trans (halfFastOK49 host78 tags78_4).symm).trans halfNumber78_49

theorem number78_Grams7 : (treeFast50 host78 tags78_4 + 0) = 723662969671347011629727549016453120 := by
  rw [add_zero]
  exact ((treeFastOK50 host78 tags78_4).trans (halfFastOK50 host78 tags78_4).symm).trans halfNumber78_50

theorem number78_Grams8 : (treeFast51 host78 tags78_4 + 0) = 254099047143962035115717820009354240 := by
  rw [add_zero]
  exact ((treeFastOK51 host78 tags78_4).trans (halfFastOK51 host78 tags78_4).symm).trans halfNumber78_51

theorem number78_Grams9 : (symFast53 host78 tags78_3 + 0) = -24664962434694841975135813285939200 := by
  rw [add_zero]
  exact ((symFastOK53 host78 tags78_3).trans (quadFastOK53 host78 computedSymm78 tags78_3 tagOK78_3).symm).trans halfNumber78_53

theorem number78_Grams10 : (symFast54 host78 tags78_3 + 0) = 427862967461200787259397835833344000 := by
  rw [add_zero]
  exact ((symFastOK54 host78 tags78_3).trans (quadFastOK54 host78 computedSymm78 tags78_3 tagOK78_3).symm).trans halfNumber78_54

end Erdos23Certificate90H8Core
