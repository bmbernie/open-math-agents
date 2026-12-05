import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData32 : List (Nat × (OutsideKey → Int)) := [
  (5165257646545920000000000000, cutPair 25 (matrix 6 0x4c) 0x3f 0x100010117 0x0),
  (814408520975280000000000000, cutPair 25 (matrix 6 0x4c) 0x3c 0xe0004042f 0x0),
  (36685068512400000000000000, cutPair 25 (matrix 6 0x4c) 0x1a 0x1010103b0010103a 0x0)
]

def g32 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4c) pairData32

end Erdos23Certificate89H8Core
