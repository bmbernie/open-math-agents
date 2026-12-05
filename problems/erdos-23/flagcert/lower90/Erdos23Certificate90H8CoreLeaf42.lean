import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos42 : List (List (Fin 6)) := [[0, 1, 2, 4, 3, 5], [0, 1, 2, 3, 4, 5]]

def data42 : List (Nat × (OutsideKey → Int)) :=
  [(73193168254296182400000000000000, cutPair 25 (matrix 6 0x4d) 0x1c 0x404042700040426 0x0), (63892358812265195520000000000000, cutPair 25 (matrix 6 0x4d) 0x12 0x1500153211001522 0x0), (8792442436613552640000000000000, cutPair 25 (matrix 6 0x4d) 0x1 0x1514143414141434 0x0)]
def g42 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4d) data42

def tg42 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x4d autos42) data42

end Erdos23Certificate90H8Core
