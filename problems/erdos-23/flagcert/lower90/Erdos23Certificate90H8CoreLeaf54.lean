import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos54 : List (List (Fin 3)) := [[1, 0, 2], [0, 1, 2]]

def codes54 : List Nat := [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 18, 20, 21, 24, 25, 26, 28, 29, 36, 40, 41, 42, 43, 44, 72, 74, 76, 90, 92, 108]
def ranks54 : Array Nat := #[0, 1, 2, 3, 4, 5, 32, 32, 6, 7, 8, 9, 10, 11, 32, 32, 32, 32, 12, 32, 13, 14, 32, 32, 15, 16, 17, 32, 18, 19, 32, 32, 32, 32, 32, 32, 20, 32, 32, 32, 21, 22, 23, 24, 25, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 26, 32, 27, 32, 28, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 29, 32, 30, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32]
def vectors54 : List (Nat × Array Int) := [(10838799204811315200, #[-1825, -7496, 17587, -3129, 17587, -3129, -19392, 2965, -1321, -10153, -1321, -10153, -573, 12764, 16993, -25444, 3398, -33304, 7070, 898, -573, -25444, 3398, 7070, 898, -33304, 24845, 19112, 19112, -21915, 48055, -21915])]
def coefficient54 := denseCoefficient 128 32 vectors54 ranks54
def g54 (A : Matrix 8) : Int := orbitGram 25 A (matrix 3 0x1) autos54 coefficient54
def tg54 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  orbitGramRoots 25 A 3 (taggedRepresentatives tags 0x1) (orbitCoefficient autos54 coefficient54)


end Erdos23Certificate90H8Core
