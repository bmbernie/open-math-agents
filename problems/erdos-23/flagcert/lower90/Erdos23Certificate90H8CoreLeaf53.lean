import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos53 : List (List (Fin 3)) := [[2, 1, 0], [1, 2, 0], [2, 0, 1], [0, 2, 1], [1, 0, 2], [0, 1, 2]]

def codes53 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 36, 38, 40, 41, 42, 43, 44, 46, 54, 56, 57, 58, 60, 62, 72, 74, 76, 78, 90, 92, 94, 108, 110, 126]
def ranks53 : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 50, 50, 16, 50, 17, 18, 19, 50, 20, 21, 22, 50, 23, 24, 25, 50, 50, 50, 50, 50, 26, 50, 27, 50, 28, 29, 30, 31, 32, 50, 33, 50, 50, 50, 50, 50, 50, 50, 34, 50, 35, 36, 37, 50, 38, 50, 39, 50, 50, 50, 50, 50, 50, 50, 50, 50, 40, 50, 41, 50, 42, 50, 43, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 44, 50, 45, 50, 46, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 47, 50, 48, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 49, 50]
def vectors53 : List (Nat × Array Int) := [(5007040343065041600, #[4849, -17740, -3286, -10871, -3286, -10871, 13492, 10623, -3286, -10871, 13492, 10623, 13492, 10623, 11311, -8184, -7125, 7124, -6484, 8280, 7124, -6484, 8280, 3635, 9365, 10482, -7125, 8280, 7124, -6484, 3635, 9365, 8280, 10482, -19690, 3635, 9365, -34301, -34301, -25524, -7125, 8280, 8280, 10482, -19690, -34301, -25524, -19690, -25524, 8586])]
def coefficient53 := denseCoefficient 128 50 vectors53 ranks53
def g53 (A : Matrix 8) : Int := orbitGram 25 A (matrix 3 0x0) autos53 coefficient53
def tg53 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  orbitGramRoots 25 A 3 (taggedRepresentatives tags 0x0) (orbitCoefficient autos53 coefficient53)

end Erdos23Certificate90H8Core
