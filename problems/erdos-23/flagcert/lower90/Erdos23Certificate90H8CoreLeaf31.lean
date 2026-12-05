import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos31 : List (List (Fin 6)) := [[0, 1, 2, 3, 5, 4], [0, 1, 2, 3, 4, 5]]

def data31 : List (Nat × (OutsideKey → Int)) :=
  [(395814867377006246400000000000000, edgePair 25 (matrix 6 0xce2) (-1) (-180)), (309792020874224676480000000000000, cutPair 25 (matrix 6 0xce2) 0x6 0x111010101010b02 0x0), (146913897141855486720000000000000, cutPair 25 (matrix 6 0xce2) 0x38 0x1000100a5a 0x0), (13845003552689379840000000000000, cutPair 25 (matrix 6 0xce2) 0x1 0x110011001100f50 0x0), (262350479401221657600000000000000, cutPair 25 (matrix 6 0xce2) 0x38 0x1000100010085e 0x0), (174176185696434472320000000000000, cutPair 25 (matrix 6 0xce2) 0x6 0x111010101010a0a 0x0), (62966779859669938560000000000000, cutPair 25 (matrix 6 0xce2) 0x38 0x10001000100a5a 0x0)]
def g31 (A : Matrix 8) : Int := pairScore A (matrix 6 0xce2) data31

def tg31 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0xce2 autos31) data31

end Erdos23Certificate90H8Core
