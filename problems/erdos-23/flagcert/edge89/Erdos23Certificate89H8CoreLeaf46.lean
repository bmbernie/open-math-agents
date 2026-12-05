import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData46 : List (Nat × (OutsideKey → Int)) := [
  (1082209521115800000000000000, cutPair 25 (matrix 6 0x44d) 0x25 0x400000015151515 0x0),
  (616309151008320000000000000, cutPair 25 (matrix 6 0x44d) 0x1 0x1514141414141434 0x0),
  (119837890473840000000000000, cutPair 25 (matrix 6 0x44d) 0x3a 0x10101010101032 0x0),
  (1369575891129600000000000000, edgePair 25 (matrix 6 0x44d) 1 178)
]

def g46 (A : Matrix 8) : Int := pairScore A (matrix 6 0x44d) pairData46

end Erdos23Certificate89H8Core
