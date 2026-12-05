import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos32 : List (List (Fin 6)) := [[1, 0, 2, 3, 5, 4], [0, 1, 2, 3, 5, 4], [1, 0, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]]

def data32 : List (Nat × (OutsideKey → Int)) :=
  [(1049414419876235656320000000000000, edgePair 25 (matrix 6 0xce6) (-1) (-180)), (447634375578224271360000000000000, cutPair 25 (matrix 6 0xce6) 0x6 0x111010101010b02 0x0), (192281969194482847680000000000000, cutPair 25 (matrix 6 0xce6) 0xb 0x111001100110011 0x0), (249105350088847042560000000000000, cutPair 25 (matrix 6 0xce6) 0x3c 0x100010001080f 0x0), (294338685221842060800000000000000, cutPair 25 (matrix 6 0xce6) 0x38 0x100010081e 0x0), (271812908581090873920000000000000, cutPair 25 (matrix 6 0xce6) 0x7 0x101010101010701 0x0), (7144196982378825600000000000000, cutPair 25 (matrix 6 0xce6) 0x3 0x110011001100f10 0x0)]
def g32 (A : Matrix 8) : Int := pairScore A (matrix 6 0xce6) data32

def tg32 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0xce6 autos32) data32

end Erdos23Certificate90H8Core
