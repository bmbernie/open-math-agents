import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData17 : List (Nat × (OutsideKey → Int)) := [
  (106386698685960000000000000, cutPair 25 (matrix 6 0x56) 0x9 0x1115101d10150014 0x0),
  (242121452181840000000000000, cutPair 25 (matrix 6 0x56) 0x12 0x1010131a1010121a 0x0),
  (840088068933960000000000000, cutPair 25 (matrix 6 0x56) 0x12 0x1010121a1010121a 0x0)
]

def g17 (A : Matrix 8) : Int := pairScore A (matrix 6 0x56) pairData17

end Erdos23Certificate89H8Core
