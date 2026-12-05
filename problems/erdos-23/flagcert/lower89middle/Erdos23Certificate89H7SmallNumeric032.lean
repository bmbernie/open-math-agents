import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B32 : Matrix 7 := Erd23Core.matrix 7 0x10408b

def tags32_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [4, 5]), (0, [4, 6]), (1, [5, 6])]

def tags32_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [1, 0, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (3, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [4, 5, 0]), (0, [0, 4, 6]), (1, [5, 6, 0]), (0, [1, 2, 3]), (1, [1, 4, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 4, 3]), (0, [1, 3, 5]), (0, [1, 3, 6]), (3, [4, 1, 5]), (1, [1, 4, 6]), (1, [5, 6, 1]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (1, [4, 5, 2]), (0, [2, 4, 6]), (1, [5, 6, 2]), (1, [4, 5, 3]), (0, [3, 4, 6]), (1, [5, 6, 3]), (3, [5, 4, 6])]

theorem value29_32 : score29 B32 tags32_3 = (1511856040446462533260162032000) := by
  decide +kernel

theorem value37_32 : score37 B32 tags32_3 = (-2042638031803489341105141734400) := by
  decide +kernel

theorem value48_32 : score48 B32 tags32_3 = (-1661306652117309767655460636800) := by
  decide +kernel

theorem value49_32 : score49 B32 tags32_2 = (-567457307525423266236519696000) := by
  decide +kernel

theorem value51_32 : score51 B32 tags32_2 = (49678217950167832442330390400) := by
  decide +kernel

end Erdos23Certificate89H7Small
