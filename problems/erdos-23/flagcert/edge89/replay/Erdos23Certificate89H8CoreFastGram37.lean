import Erdos23Certificate89H8CoreTagged
import Erdos23Certificate89H8Matrix37Checked

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def fastTagged37 (A : Matrix 8) (ts : List (RootTag 8)) : Int :=
  orbitGramRoots 25 A 3 (taggedRepresentatives ts 0x1) (orbitCoefficient aut89_37 indexed37)

theorem fastTagged_eq37 (A : Matrix 8) (ts : List (RootTag 8)) :
    fastTagged37 A ts = tg37 A ts := by
  unfold fastTagged37 tg37
  rw [show indexed37 = denseCoefficient 128 32 vectors37 ranks37 from
    funext fun a => funext (indexed_eq37 a)]

end Erdos23Certificate89H8Core
