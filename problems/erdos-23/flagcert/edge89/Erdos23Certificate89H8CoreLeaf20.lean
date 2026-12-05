import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData20 : List (Nat × (OutsideKey → Int)) := [
  (6460240565033640000000000000, cutPair 25 (matrix 6 0x4ad) 0x2a 0x11000001330032 0x0),
  (5029522893050040000000000000, cutPair 25 (matrix 6 0x4ad) 0x3c 0x400020427 0x0),
  (2256131713512600000000000000, cutPair 25 (matrix 6 0x4ad) 0x3a 0x11100000133 0x0),
  (6089721373058400000000000000, edgePair 25 (matrix 6 0x4ad) 1 178)
]

def g20 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4ad) pairData20

end Erdos23Certificate89H8Core
