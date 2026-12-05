import Erdos23Certificate89H8CoreTagged
import Erdos23Certificate89H8Matrix49Checked

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def fastTagged49 (A : Matrix 8) (ts : List (RootTag 8)) : Int :=
  orbitGramRoots 25 A 2 (taggedRepresentatives ts 0x0) (orbitCoefficient aut89_49 indexed49)

theorem fastTagged_eq49 (A : Matrix 8) (ts : List (RootTag 8)) :
    fastTagged49 A ts = tg49 A ts := by
  unfold fastTagged49 tg49
  rw [show indexed49 = denseCoefficient 32 8 vectors49 ranks49 from
    funext fun a => funext (indexed_eq49 a)]

end Erdos23Certificate89H8Core
