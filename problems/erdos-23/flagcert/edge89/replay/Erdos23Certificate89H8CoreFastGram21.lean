import Erdos23Certificate89H8CoreTagged
import Erdos23Certificate89H8Matrix21Checked

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def fastTagged21 (A : Matrix 8) (ts : List (RootTag 8)) : Int :=
  orbitGramRoots 25 A 4 (taggedRepresentatives ts 0xd) (orbitCoefficient aut89_21 indexed21)

theorem fastTagged_eq21 (A : Matrix 8) (ts : List (RootTag 8)) :
    fastTagged21 A ts = tg21 A ts := by
  unfold fastTagged21 tg21
  rw [show indexed21 = denseCoefficient 512 57 vectors21 ranks21 from
    funext fun a => funext (indexed_eq21 a)]

end Erdos23Certificate89H8Core
