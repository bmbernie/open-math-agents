import Erdos23Certificate89H8CoreTagged
import Erdos23Certificate89H8Matrix29Checked

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def fastTagged29 (A : Matrix 8) (ts : List (RootTag 8)) : Int :=
  orbitGramRoots 25 A 3 (taggedRepresentatives ts 0x3) (orbitCoefficient aut89_29 indexed29)

theorem fastTagged_eq29 (A : Matrix 8) (ts : List (RootTag 8)) :
    fastTagged29 A ts = tg29 A ts := by
  unfold fastTagged29 tg29
  rw [show indexed29 = denseCoefficient 128 12 vectors29 ranks29 from
    funext fun a => funext (indexed_eq29 a)]

end Erdos23Certificate89H8Core
