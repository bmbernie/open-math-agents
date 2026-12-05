import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos40 : List (List (Fin 6)) := [[0, 2, 1, 5, 4, 3], [0, 1, 2, 5, 4, 3], [0, 2, 1, 4, 5, 3], [0, 1, 2, 4, 5, 3], [0, 2, 1, 5, 3, 4], [0, 1, 2, 5, 3, 4], [0, 2, 1, 3, 5, 4], [0, 1, 2, 3, 5, 4], [0, 2, 1, 4, 3, 5], [0, 1, 2, 4, 3, 5], [0, 2, 1, 3, 4, 5], [0, 1, 2, 3, 4, 5]]

def data40 : List (Nat × (OutsideKey → Int)) :=
  [(14859604938208060800000000000000, cutPair 25 (matrix 6 0x3) 0x6 0x5717170317030302 0x0), (118436129549268854400000000000000, cutPair 25 (matrix 6 0x3) 0x0 0x5757575657565640 0x0), (3101032863435386880000000000000, cutPair 25 (matrix 6 0x3) 0x0 0x5756565656565642 0x0), (4151761704425079360000000000000, cutPair 25 (matrix 6 0x3) 0x3d 0x404040504050545 0x0)]
def g40 (A : Matrix 8) : Int := pairScore A (matrix 6 0x3) data40

def tg40 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x3 autos40) data40

end Erdos23Certificate90H8Core
