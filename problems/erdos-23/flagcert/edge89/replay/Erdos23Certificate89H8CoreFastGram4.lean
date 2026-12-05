import Erdos23Certificate89H8CoreTagged
import Erdos23Certificate89H8CoreTree4Proof
import Erdos23Certificate89H8CompactPacked4Checked

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

def fastTagged4 (A : Matrix 8) (ts : List (RootTag 8)) : Int :=
  treeFast4 A ts

theorem fastTagged_eq4 (A : Matrix 8) (ts : List (RootTag 8)) :
    fastTagged4 A ts = tg4 A ts := by
  rw [show treeFast4 A ts = fastPacked4 A ts from treeFastOK4 A ts, fastPacked4_eq]

end Erdos23Certificate89H8Core
