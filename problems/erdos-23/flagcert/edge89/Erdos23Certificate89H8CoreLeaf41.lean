import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData41 : List (Nat × (OutsideKey → Int)) := [
  (209104890520680000000000000, cutPair 25 (matrix 6 0x456) 0x32 0x100010101010131a 0x0),
  (689679288033120000000000000, cutPair 25 (matrix 6 0x456) 0x9 0x1015001500150015 0x0),
  (7931311812380880000000000000, edgePair 25 (matrix 6 0x456) 1 178)
]

def g41 (A : Matrix 8) : Int := pairScore A (matrix 6 0x456) pairData41

end Erdos23Certificate89H8Core
