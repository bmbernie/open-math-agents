import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData28 : List (Nat × (OutsideKey → Int)) := [
  (3795070337607780000000000000, cutPair 25 (matrix 6 0xce6) 0xb 0x111001100110011 0x0),
  (187093849413240000000000000, cutPair 25 (matrix 6 0xce6) 0x3 0x111011001100710 0x0),
  (7777234524628800000000000000, cutPair 25 (matrix 6 0xce6) 0x6 0x111010101010b02 0x0),
  (3716197440306120000000000000, cutPair 25 (matrix 6 0xce6) 0x38 0x100010081e 0x0),
  (2311159316281200000000000000, cutPair 25 (matrix 6 0xce6) 0x3 0x110011001100710 0x0),
  (5378031043917840000000000000, cutPair 25 (matrix 6 0xce6) 0x34 0x10001000f0e 0x1),
  (1715026952954700000000000000, cutPair 25 (matrix 6 0xce6) 0x7 0x101010101010701 0x0),
  (130231993219020000000000000, cutPair 25 (matrix 6 0xce6) 0x3 0x110011001100f10 0x0),
  (8191775798818920000000000000, edgePair 25 (matrix 6 0xce6) (-1) (-178))
]

def g28 (A : Matrix 8) : Int := pairScore A (matrix 6 0xce6) pairData28

end Erdos23Certificate89H8Core
