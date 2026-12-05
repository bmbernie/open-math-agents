import Erdos23Certificate89H8CoreTagged
import Erdos23Certificate89H8Matrix31Checked

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def fastTagged31 (A : Matrix 8) (ts : List (RootTag 8)) : Int :=
  orbitGramRoots 25 A 4 (taggedRepresentatives ts 0xb) (orbitCoefficient aut89_31 indexed31)

theorem fastTagged_eq31 (A : Matrix 8) (ts : List (RootTag 8)) :
    fastTagged31 A ts = tg31 A ts := by
  unfold fastTagged31 tg31
  rw [show indexed31 = denseCoefficient 512 67 vectors31 ranks31 from
    funext fun a => funext (indexed_eq31 a)]

end Erdos23Certificate89H8Core
