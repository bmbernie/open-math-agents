import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B22 : Matrix 7 := Erd23Core.matrix 7 0x2084b

def tags22_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags22_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (3, [0, 2, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (3, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 4, 5]), (1, [0, 4, 6]), (0, [0, 5, 6]), (0, [1, 2, 3]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [2, 6, 1]), (0, [1, 3, 4]), (1, [1, 5, 3]), (0, [1, 3, 6]), (1, [1, 5, 4]), (0, [1, 4, 6]), (1, [1, 5, 6]), (0, [2, 3, 4]), (0, [2, 3, 5]), (1, [2, 6, 3]), (0, [2, 4, 5]), (1, [2, 6, 4]), (1, [2, 6, 5]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_22 : score29 B22 tags22_3 = (-1532056977741388617404410694400) := by
  decide +kernel

theorem value37_22 : score37 B22 tags22_3 = (-1531655957242976959384647148800) := by
  decide +kernel

theorem value48_22 : score48 B22 tags22_3 = (-794477010369854439938828179200) := by
  decide +kernel

theorem value49_22 : score49 B22 tags22_2 = (-1466249451903254575340185248000) := by
  decide +kernel

theorem value51_22 : score51 B22 tags22_2 = (-292563821053431016752500006400) := by
  decide +kernel

end Erdos23Certificate89H7Small
