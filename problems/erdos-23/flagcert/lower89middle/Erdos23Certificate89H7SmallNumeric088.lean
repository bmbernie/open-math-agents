import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B88 : Matrix 7 := Erd23Core.matrix 7 0x1005b3

def tags88_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (1, [5, 6])]

def tags88_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (0, [0, 3, 4]), (1, [0, 5, 3]), (0, [0, 3, 6]), (1, [0, 5, 4]), (0, [0, 4, 6]), (3, [5, 0, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (3, [1, 3, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 4, 5]), (1, [1, 4, 6]), (1, [5, 6, 1]), (3, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [5, 6, 2]), (0, [3, 4, 5]), (0, [3, 4, 6]), (1, [5, 6, 3]), (1, [5, 6, 4])]

theorem value29_88 : score29 B88 tags88_3 = (2752550364671477986672073001600) := by
  decide +kernel

theorem value37_88 : score37 B88 tags88_3 = (5048605079520700636377668275200) := by
  decide +kernel

theorem value48_88 : score48 B88 tags88_3 = (-3296047469591656659992888160000) := by
  decide +kernel

theorem value49_88 : score49 B88 tags88_2 = (327299100086031205648635504000) := by
  decide +kernel

theorem value51_88 : score51 B88 tags88_2 = (423253752293611051388738870400) := by
  decide +kernel

end Erdos23Certificate89H7Small
