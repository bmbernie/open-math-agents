import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate101To102H8TagsTagModelData

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos23 : List (List (Fin 2)) := [[1, 0], [0, 1]]
theorem autOK23 : autos23 = prunedRoots (matrix 2 0x1) (matrix 2 0x1) := by decide +kernel

def codes23 : List Nat := [2, 3, 4, 5, 10, 20]
def ranks23 : Array Nat := #[6, 6, 0, 1, 2, 3, 6, 6, 6, 6, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
def vectors23 : List (Nat × Array Int) := [(29067868182124800, #[-58338, -26310, 58338, 26310, 30074, -30074])]
def coefficient23 := denseCoefficient 32 6 vectors23 ranks23
def g23 (A : Matrix 8) : Int := orbitGram 25 A (matrix 2 0x1) autos23 coefficient23
def tg23 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  orbitGramRoots 25 A 2 (taggedRepresentatives tags 0x1) (orbitCoefficient autos23 coefficient23)

end Erdos23Certificate101To102H8Core
