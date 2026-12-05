import Erdos23Certificate89H8CoreTagged
import Erdos23Certificate89H8Matrix15Checked

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def fastTagged15 (A : Matrix 8) (ts : List (RootTag 8)) : Int :=
  orbitGramRoots 25 A 4 (taggedRepresentatives ts 0x1e) (orbitCoefficient aut89_15 indexed15)

theorem fastTagged_eq15 (A : Matrix 8) (ts : List (RootTag 8)) :
    fastTagged15 A ts = tg15 A ts := by
  unfold fastTagged15 tg15
  rw [show indexed15 = denseCoefficient 512 46 vectors15 ranks15 from
    funext fun a => funext (indexed_eq15 a)]

end Erdos23Certificate89H8Core
