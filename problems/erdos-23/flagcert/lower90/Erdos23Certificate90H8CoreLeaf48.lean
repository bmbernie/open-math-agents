import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos48 : List (List (Fin 3)) := [[0, 2, 1], [0, 1, 2]]

def codes48 : List Nat := [4, 5, 8, 9, 20, 21, 24, 25, 36, 44, 72, 76]
def ranks48 : Array Nat := #[12, 12, 12, 12, 0, 1, 12, 12, 2, 3, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 4, 5, 12, 12, 6, 7, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 8, 12, 12, 12, 12, 12, 12, 12, 9, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 10, 12, 12, 12, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12]
def vectors48 : List (Nat × Array Int) := [(2834374816976462400, #[-19109, 9366, 19109, -9366, -14813, -17394, 14813, 17394, -2609, 63391, 2609, -63391]), (1031465549486107200, #[34892, -12300, -34892, 12300, 6470, 12320, -6470, -12320, -1395, -58615, 1395, 58615]), (316269211002484800, #[32172, 21703, -32172, -21703, -2059, 21946, 2059, -21946, -54163, 8625, 54163, -8625]), (1019338154195126400, #[37385, 6591, -37385, -6591, 4931, 19670, -4931, -19670, -18917, -52819, 18917, 52819])]
def coefficient48 := denseCoefficient 128 12 vectors48 ranks48
def g48 (A : Matrix 8) : Int := orbitGram 25 A (matrix 3 0x3) autos48 coefficient48
def tg48 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  orbitGramRoots 25 A 3 (taggedRepresentatives tags 0x3) (orbitCoefficient autos48 coefficient48)

end Erdos23Certificate90H8Core
