import Erdos23Certificate89H8CoreTagged
import Erdos23Certificate89H8Matrix51Checked

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def fastTagged51 (A : Matrix 8) (ts : List (RootTag 8)) : Int :=
  orbitGramRoots 25 A 2 (taggedRepresentatives ts 0x1) (orbitCoefficient aut89_51 indexed51)

theorem fastTagged_eq51 (A : Matrix 8) (ts : List (RootTag 8)) :
    fastTagged51 A ts = tg51 A ts := by
  unfold fastTagged51 tg51
  rw [show indexed51 = denseCoefficient 32 6 vectors51 ranks51 from
    funext fun a => funext (indexed_eq51 a)]

end Erdos23Certificate89H8Core
