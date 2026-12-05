import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData56 : List (Nat × (OutsideKey → Int)) := [
  (131210261712684000000000000, edgePair 25 (matrix 6 0x44b) (-1) (-178))
]

def g56 (A : Matrix 8) : Int := pairScore A (matrix 6 0x44b) pairData56

end Erdos23Certificate89H8Core
