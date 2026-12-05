import Erdos23Certificate89H8CoreTagged
import Erdos23Certificate89H8Matrix43Checked

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def fastTagged43 (A : Matrix 8) (ts : List (RootTag 8)) : Int :=
  orbitGramRoots 25 A 4 (taggedRepresentatives ts 0x3) (orbitCoefficient aut89_43 indexed43)

theorem fastTagged_eq43 (A : Matrix 8) (ts : List (RootTag 8)) :
    fastTagged43 A ts = tg43 A ts := by
  unfold fastTagged43 tg43
  rw [show indexed43 = denseCoefficient 512 81 vectors43 ranks43 from
    funext fun a => funext (indexed_eq43 a)]

end Erdos23Certificate89H8Core
