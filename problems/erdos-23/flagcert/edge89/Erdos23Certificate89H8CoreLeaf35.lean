import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData35 : List (Nat × (OutsideKey → Int)) := [
  (988662596409180000000000000, cutPair 25 (matrix 6 0x4a1) 0x2 0x111055103320330 0x0),
  (571179403289880000, momentPair 25 6 [(0x4, 5009), (0x5, -2434), (0x6, -2434), (0x8, -5009), (0x9, 2434), (0xa, 2434), (0x14, 46987), (0x15, 16543), (0x18, -46987), (0x19, -16543), (0x24, 46987), (0x26, 16543), (0x28, -46987), (0x2a, -16543), (0x34, -452), (0x38, 452)]),
  (651159966095100000000000000, cutPair 25 (matrix 6 0x4a1) 0x38 0x4400220676 0x0),
  (172419822008280000000000000, cutPair 25 (matrix 6 0x4a1) 0x0 0x111055403320660 0x0),
  (78404425928136000, momentPair 25 6 [(0x5, 30004), (0x6, -30004), (0x9, -30004), (0xa, 30004), (0x14, 39996), (0x15, -316), (0x18, -39996), (0x19, 316), (0x24, -39996), (0x26, 316), (0x28, 39996), (0x2a, -316)])
]

def g35 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4a1) pairData35

end Erdos23Certificate89H8Core
