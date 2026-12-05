import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B94 : Matrix 7 := Erd23Core.matrix 7 0x99b3

def tags94_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags94_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (0, [0, 3, 4]), (0, [0, 3, 5]), (1, [0, 6, 3]), (0, [0, 4, 5]), (1, [0, 6, 4]), (1, [0, 6, 5]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (3, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 5, 6]), (3, [2, 3, 4]), (3, [2, 3, 5]), (1, [2, 3, 6]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_94 : score29 B94 tags94_3 = (-899828339454399108640293792000) := by
  decide +kernel

theorem value37_94 : score37 B94 tags94_3 = (-2278329536911473672859481356800) := by
  decide +kernel

theorem value48_94 : score48 B94 tags94_3 = (2805422450559042916901194156800) := by
  decide +kernel

theorem value49_94 : score49 B94 tags94_2 = (-614758980076105754462070960000) := by
  decide +kernel

theorem value51_94 : score51 B94 tags94_2 = (-365109231231080814045619497600) := by
  decide +kernel

end Erdos23Certificate89H7Small
