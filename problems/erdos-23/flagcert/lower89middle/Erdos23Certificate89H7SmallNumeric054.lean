import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B54 : Matrix 7 := Erd23Core.matrix 7 0x41b13

def tags54_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (1, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags54_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (1, [0, 2, 6]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [3, 6, 0]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 5, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 5, 4]), (0, [1, 4, 6]), (1, [1, 5, 6]), (3, [4, 2, 3]), (1, [2, 5, 3]), (1, [3, 6, 2]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 5, 6]), (1, [3, 4, 5]), (3, [3, 4, 6]), (1, [3, 6, 5]), (0, [4, 5, 6])]

theorem value29_54 : score29 B54 tags54_3 = (1896003151224906060954646444800) := by
  decide +kernel

theorem value37_54 : score37 B54 tags54_3 = (2280431749169613002449632854400) := by
  decide +kernel

theorem value48_54 : score48 B54 tags54_3 = (2228611807838111134411785120000) := by
  decide +kernel

theorem value49_54 : score49 B54 tags54_2 = (274725913642359331376823984000) := by
  decide +kernel

theorem value51_54 : score51 B54 tags54_2 = (551308971522440724753236630400) := by
  decide +kernel

end Erdos23Certificate89H7Small
