import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def vectors49 : List (Nat × Array Int) := [
    (29221423150500, #[14251, 28350, -14251, -28350, -62973, 5251, 62973, -5251])
  ]
def ranks49 : Array Nat := #[8, 8, 0, 1, 2, 3, 8, 8, 8, 8, 4, 8, 8, 8, 5, 8, 8, 8, 8, 8, 6, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8]
def autos49 : List (List (Fin 2)) := [[1, 0], [0, 1]]

def g49 (A : Matrix 8) : Int := orbitGram 25 A (matrix 2 0x0) autos49
  (denseCoefficient 32 8 vectors49 ranks49)

end Erdos23Certificate89H8Core
