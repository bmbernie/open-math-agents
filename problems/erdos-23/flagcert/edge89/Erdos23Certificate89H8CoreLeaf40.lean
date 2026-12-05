import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData40 : List (Nat × (OutsideKey → Int)) := [
  (405370007062020000000000000, cutPair 25 (matrix 6 0x4b) 0x1e 0x115155700000002 0x0),
  (490051373544810000000000000, cutPair 25 (matrix 6 0x4b) 0x31 0x555440005555 0x0),
  (916515295001460000000000000, edgePair 25 (matrix 6 0x4b) (-1) (-178))
]

def g40 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4b) pairData40

end Erdos23Certificate89H8Core
