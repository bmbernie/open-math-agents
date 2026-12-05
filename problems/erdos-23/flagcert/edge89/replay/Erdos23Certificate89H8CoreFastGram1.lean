import Erdos23Certificate89H8CoreTagged
import Erdos23Certificate89H8Matrix1Checked

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def fastTagged1 (A : Matrix 8) (ts : List (RootTag 8)) : Int :=
  orbitGramRoots 25 A 4 (taggedRepresentatives ts 0xc) (orbitCoefficient aut89_1 indexed1)

theorem fastTagged_eq1 (A : Matrix 8) (ts : List (RootTag 8)) :
    fastTagged1 A ts = tg1 A ts := by
  unfold fastTagged1 tg1
  rw [show indexed1 = denseCoefficient 512 70 vectors1 ranks1 from
    funext fun a => funext (indexed_eq1 a)]

end Erdos23Certificate89H8Core
