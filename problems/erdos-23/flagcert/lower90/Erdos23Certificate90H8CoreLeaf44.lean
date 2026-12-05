import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos44 : List (List (Fin 2)) := [[1, 0], [0, 1]]

def codes44 : List Nat := [2, 3, 4, 5, 10, 20]
def ranks44 : Array Nat := #[6, 6, 0, 1, 2, 3, 6, 6, 6, 6, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
def vectors44 : List (Nat × Array Int) := [(321727763400422400, #[29953, 35336, -29953, -35336, -53425, 53425])]
def coefficient44 := denseCoefficient 32 6 vectors44 ranks44
def g44 (A : Matrix 8) : Int := orbitGram 25 A (matrix 2 0x1) autos44 coefficient44
def tg44 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  orbitGramRoots 25 A 2 (taggedRepresentatives tags 0x1) (orbitCoefficient autos44 coefficient44)

end Erdos23Certificate90H8Core
