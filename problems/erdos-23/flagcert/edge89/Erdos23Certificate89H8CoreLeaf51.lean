import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def vectors51 : List (Nat × Array Int) := [
    (11008000905300, #[29953, 35336, -29953, -35336, -53425, 53425])
  ]
def ranks51 : Array Nat := #[6, 6, 0, 1, 2, 3, 6, 6, 6, 6, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
def autos51 : List (List (Fin 2)) := [[1, 0], [0, 1]]

def g51 (A : Matrix 8) : Int := orbitGram 25 A (matrix 2 0x1) autos51
  (denseCoefficient 32 6 vectors51 ranks51)

end Erdos23Certificate89H8Core
