import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData34 : List (Nat × (OutsideKey → Int)) := [
  (284309280971100000000000000, cutPair 25 (matrix 6 0x1e) 0x3c 0x8000e010f 0x0),
  (169209878513445000000000000, cutPair 25 (matrix 6 0x1e) 0x1c 0xf111f0008000e 0x0)
]

def g34 (A : Matrix 8) : Int := pairScore A (matrix 6 0x1e) pairData34

end Erdos23Certificate89H8Core
