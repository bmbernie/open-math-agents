import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData24 : List (Nat × (OutsideKey → Int)) := [
  (223167500117100000000000000, cutPair 25 (matrix 6 0xb) 0xe 0x1557011701170002 0x0),
  (202990712435280000000000000, cutPair 25 (matrix 6 0xb) 0x33 0x1000511051105551 0x0),
  (358902253612980000000000000, cutPair 25 (matrix 6 0xb) 0x35 0x504050505054505 0x0),
  (776500616845800000000000000, edgePair 25 (matrix 6 0xb) (-1) (-178))
]

def g24 (A : Matrix 8) : Int := pairScore A (matrix 6 0xb) pairData24

end Erdos23Certificate89H8Core
