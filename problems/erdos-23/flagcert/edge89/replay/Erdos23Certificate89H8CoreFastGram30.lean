import Erdos23Certificate89H8CoreTagged
import Erdos23Certificate89H8Matrix30Checked

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def fastTagged30 (A : Matrix 8) (ts : List (RootTag 8)) : Int :=
  orbitGramRoots 25 A 4 (taggedRepresentatives ts 0x1) (orbitCoefficient aut89_30 indexed30)

theorem fastTagged_eq30 (A : Matrix 8) (ts : List (RootTag 8)) :
    fastTagged30 A ts = tg30 A ts := by
  unfold fastTagged30 tg30
  rw [show indexed30 = denseCoefficient 512 110 vectors30 ranks30 from
    funext fun a => funext (indexed_eq30 a)]

end Erdos23Certificate89H8Core
