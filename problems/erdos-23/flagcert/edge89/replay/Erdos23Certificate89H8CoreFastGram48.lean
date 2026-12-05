import Erdos23Certificate89H8CoreTagged
import Erdos23Certificate89H8Matrix48Checked

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def fastTagged48 (A : Matrix 8) (ts : List (RootTag 8)) : Int :=
  orbitGramRoots 25 A 3 (taggedRepresentatives ts 0x0) (orbitCoefficient aut89_48 indexed48)

theorem fastTagged_eq48 (A : Matrix 8) (ts : List (RootTag 8)) :
    fastTagged48 A ts = tg48 A ts := by
  unfold fastTagged48 tg48
  rw [show indexed48 = denseCoefficient 128 50 vectors48 ranks48 from
    funext fun a => funext (indexed_eq48 a)]

end Erdos23Certificate89H8Core
