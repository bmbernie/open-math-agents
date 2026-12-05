import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData16 : List (Nat × (OutsideKey → Int)) := [
  (357679417995900000000000000, cutPair 25 (matrix 6 0xd) 0x3d 0x4000500050415 0x0),
  (836419562082720000000000000, cutPair 25 (matrix 6 0xd) 0xc 0x537042704270006 0x0),
  (647491459243860000000000000, cutPair 25 (matrix 6 0xd) 0x5 0x1507150515050504 0x0),
  (867601870318260000000000000, cutPair 25 (matrix 6 0xd) 0x33 0x1111111111111111 0x0)
]

def g16 (A : Matrix 8) : Int := pairScore A (matrix 6 0xd) pairData16

end Erdos23Certificate89H8Core
