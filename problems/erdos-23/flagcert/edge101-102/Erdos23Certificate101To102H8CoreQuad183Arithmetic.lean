import Erdos23Certificate101To102H8CoreQuad183Part0
import Erdos23Certificate101To102H8CoreQuad183Part7
import Erdos23Certificate101To102H8CoreQuad183Part14
import Erdos23Certificate101To102H8CoreQuad183Part21
import Erdos23Certificate101To102H8CoreQuad183Part28
import Erdos23Certificate101To102H8CoreQuad183Part35
import Erdos23Certificate101To102H8CoreQuad183Part42
import Erdos23Certificate101To102H8CoreQuad183Part49
import Erdos23Certificate101To102H8CoreRankSym33Proof

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem number183_33 : quadFast33 B183 tags183_4 = (-26831639430142119476209405537320960) := by
  have chunks : vectors33 = symRows33_0 ++ symRows33_7 ++ symRows33_14 ++ symRows33_21 ++ symRows33_28 ++ symRows33_35 ++ symRows33_42 ++ symRows33_49 := rfl
  rw [quadFast33, chunks]
  simp only [gramSquareScore_append, quad183Part0, quad183Part7, quad183Part14, quad183Part21, quad183Part28, quad183Part35, quad183Part42, quad183Part49, autos33, List.length_cons, List.length_nil, Nat.reduceAdd]
  decide +kernel

end Erdos23Certificate101To102H8Core
