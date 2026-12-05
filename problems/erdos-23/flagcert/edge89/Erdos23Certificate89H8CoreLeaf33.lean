import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData33 : List (Nat × (OutsideKey → Int)) := [
  (2162584788805980000000000000, cutPair 25 (matrix 6 0x44c) 0x5 0x1505050505050505 0x0),
  (495766690428240000, momentPair 25 6 [(0x0, -10391), (0x1, -23869), (0x2, 10761), (0x3, 33059), (0x4, 10761), (0x5, 33059), (0x8, -33339), (0xa, 3438), (0xc, 3438), (0x10, -33339), (0x12, 3438), (0x14, 3438), (0x18, -13003), (0x1a, 4268), (0x1c, 4268), (0x20, -33339), (0x22, 3438), (0x24, 3438), (0x28, -13003), (0x2a, 4268), (0x2c, 4268), (0x30, -13003), (0x32, 4268), (0x34, 4268), (0x38, 52135), (0x3a, -9084), (0x3c, -9084)])
]

def g33 (A : Matrix 8) : Int := pairScore A (matrix 6 0x44c) pairData33

end Erdos23Certificate89H8Core
