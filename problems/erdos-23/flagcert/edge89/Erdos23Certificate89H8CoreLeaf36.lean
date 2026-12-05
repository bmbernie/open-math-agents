import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData36 : List (Nat × (OutsideKey → Int)) := [
  (80707150727280000000000000, cutPair 25 (matrix 6 0x49e) 0x3 0x1111111111111110 0x0),
  (324662856334740000000000000, cutPair 25 (matrix 6 0x49e) 0x33 0x100011101115 0x0),
  (473237383809960000000000000, cutPair 25 (matrix 6 0x49e) 0x33 0x111110001113 0x0)
]

def g36 (A : Matrix 8) : Int := pairScore A (matrix 6 0x49e) pairData36

end Erdos23Certificate89H8Core
