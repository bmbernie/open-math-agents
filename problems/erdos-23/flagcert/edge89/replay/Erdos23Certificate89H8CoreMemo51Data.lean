import Erdos23Certificate89H8CoreFastGram51
import FlagReplayCoefficientMemo
import FlagReplayGramHalfProof
import CheckedCodeRanks

namespace Erdos23Certificate89H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core Erdos23Enumeration

def memo51 : CoefficientMemo := #[
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (10, 0), (12, 0), (13, 0), (20, 0)],
  [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (10, 0), (12, 0), (13, 0), (20, 0)],
  [(2, 19752365137782107615400), (3, 23302159199701818004800), (4, -19752365137782107615400), (5, -23302159199701818004800), (10, -35230865271792778665000), (12, 0), (13, 0), (20, 35230865271792778665000)],
  [(3, 27489904099110721497600), (4, -23302159199701818004800), (5, -27489904099110721497600), (10, -41562376230897393480000), (12, 0), (13, 0), (20, 41562376230897393480000)],
  [(4, 19752365137782107615400), (5, 23302159199701818004800), (10, 35230865271792778665000), (12, 0), (13, 0), (20, -35230865271792778665000)],
  [(5, 27489904099110721497600), (10, 41562376230897393480000), (12, 0), (13, 0), (20, -41562376230897393480000)],
  [],
  [],
  [],
  [],
  [(10, 62838746607869969625000), (12, 0), (13, 0), (20, -62838746607869969625000)],
  [],
  [(12, 0), (13, 0), (20, 0)],
  [(13, 0), (20, 0)],
  [],
  [],
  [],
  [],
  [],
  [],
  [(20, 62838746607869969625000)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []
]

def orbitFast51 := orbitCoefficient aut89_51 indexed51

def checkOrbitMemo51 := fun a => checkMemoRow memo51 orbitFast51 a

def memoGram51 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  halfOrbitGramRoots 25 B 2 (taggedRepresentatives tags 0x1)
    (symmetricMemoCoefficient memo51 orbitFast51)

end Erdos23Certificate89H8Core
