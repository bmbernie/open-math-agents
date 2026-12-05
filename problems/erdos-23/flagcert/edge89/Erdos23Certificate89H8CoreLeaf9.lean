import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData9 : List (Nat × (OutsideKey → Int)) := [
  (343005390590940000000000000, cutPair 25 (matrix 6 0xde) 0x3 0x1111111111111110 0x0),
  (958091705982180000000000000, cutPair 25 (matrix 6 0xde) 0x23 0x1000000011111115 0x0),
  (156836628177768000, momentPair 25 6 [(0x1, 38229), (0x2, -38229), (0x21, 59486), (0x22, -59486)]),
  (492199126794144000, momentPair 25 6 [(0x1, -48879), (0x2, 48879), (0x21, -51096), (0x22, 51096)]),
  (441443657765880000000000000, cutPair 25 (matrix 6 0xde) 0xc 0x1111000f0111000c 0x0),
  (1496235917151360000, momentPair 25 6 [(0x0, -25), (0x1, -11380), (0x2, -11380), (0x3, 31322), (0x4, 26385), (0x8, 26385), (0xc, -7606), (0x10, 26385), (0x14, -7606), (0x18, -7606), (0x1c, 7529), (0x20, -62281), (0x21, -18756), (0x22, -18756), (0x23, -14556), (0x24, -18034), (0x28, -18034), (0x2c, -5768), (0x30, -18034), (0x34, -5768), (0x38, -5768), (0x3c, 23904)])
]

def g9 (A : Matrix 8) : Int := pairScore A (matrix 6 0xde) pairData9

end Erdos23Certificate89H8Core
