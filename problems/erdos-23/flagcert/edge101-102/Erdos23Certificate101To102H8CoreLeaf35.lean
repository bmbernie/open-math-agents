import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate101To102H8TagsTagModelData

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos35 : List (List (Fin 3)) := [[0, 2, 1], [0, 1, 2]]
theorem autOK35 : autos35 = prunedRoots (matrix 3 0x3) (matrix 3 0x3) := by decide +kernel

def codes35 : List Nat := [0, 1, 2, 3, 4, 5, 8, 9, 12, 13, 18, 20, 21, 24, 25, 28, 29, 36, 40, 41, 44, 72, 76, 108]
def ranks35 : Array Nat := #[0, 1, 2, 3, 4, 5, 24, 24, 6, 7, 24, 24, 8, 9, 24, 24, 24, 24, 10, 24, 11, 12, 24, 24, 13, 14, 24, 24, 15, 16, 24, 24, 24, 24, 24, 24, 17, 24, 24, 24, 18, 19, 24, 24, 20, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 21, 24, 24, 24, 22, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24]
def vectors35 : List (Nat × Array Int) := [(32630217013291200, #[31246, 31442, -4105, -7903, -4134, -3938, -4134, -3938, -27631, 662, -14688, 26799, -21223, 26799, -21223, -9036, 30038, -27532, 44856, -3456, 411, -27532, 411, 7033]), (284468449660444800, #[0, 0, 0, 0, 41303, 22628, -41303, -22628, 0, 0, 0, 27052, 6477, -27052, -6477, 0, 0, -29782, 0, 0, -33485, 29782, 33485, 0])]
def coefficient35 := denseCoefficient 128 24 vectors35 ranks35
def g35 (A : Matrix 8) : Int := orbitGram 25 A (matrix 3 0x3) autos35 coefficient35
def tg35 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  orbitGramRoots 25 A 3 (taggedRepresentatives tags 0x3) (orbitCoefficient autos35 coefficient35)

end Erdos23Certificate101To102H8Core
