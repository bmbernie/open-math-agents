import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData39 : List (Nat × (OutsideKey → Int)) := [
  (6196108071744360000000000000, cutPair 25 (matrix 6 0x4ec) 0x3 0x110051001100530 0x0),
  (2241457686107640000000000000, cutPair 25 (matrix 6 0x4ec) 0x34 0x10005000100052a 0x0)
]

def g39 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4ec) pairData39

end Erdos23Certificate89H8Core
