import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos22 : List (List (Fin 6)) := [[0, 1, 3, 2, 5, 4], [0, 1, 2, 3, 5, 4], [0, 1, 3, 2, 4, 5], [0, 1, 2, 3, 4, 5]]

def data22 : List (Nat × (OutsideKey → Int)) :=
  [(48343113716763761280000000000000, edgePair 25 (matrix 6 0x45e) 1 180), (64058879675256681600000000000000, cutPair 25 (matrix 6 0x45e) 0x1c 0x11511150000000a 0x0), (32436996274773699840000000000000, cutPair 25 (matrix 6 0x45e) 0x3c 0x40004001f 0x0)]
def g22 (A : Matrix 8) : Int := pairScore A (matrix 6 0x45e) data22

def tg22 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x45e autos22) data22

end Erdos23Certificate90H8Core
