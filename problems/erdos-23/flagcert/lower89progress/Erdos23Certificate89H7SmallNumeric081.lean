import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B81 : Matrix 7 := Erd23Core.matrix 7 0xa4873

def tags81_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [4, 5]), (1, [4, 6]), (0, [5, 6])]

def tags81_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (3, [4, 0, 5]), (3, [4, 0, 6]), (0, [0, 5, 6]), (3, [3, 1, 2]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [2, 6, 1]), (1, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (3, [5, 1, 4]), (1, [4, 6, 1]), (1, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (1, [4, 5, 2]), (3, [6, 2, 4]), (1, [2, 6, 5]), (1, [4, 5, 3]), (1, [4, 6, 3]), (0, [3, 5, 6]), (3, [4, 5, 6])]

theorem value29_81 : score29 B81 tags81_3 = (-60740399795202806975998732800) := by
  decide +kernel

theorem value37_81 : score37 B81 tags81_3 = (-1020210272003388714250197888000) := by
  decide +kernel

theorem value48_81 : score48 B81 tags81_3 = (-962971665010041111345772790400) := by
  decide +kernel

theorem value49_81 : score49 B81 tags81_2 = (-3941059140207610830970567776000) := by
  decide +kernel

theorem value51_81 : score51 B81 tags81_2 = (546690718492961894561192313600) := by
  decide +kernel

end Erdos23Certificate89H7Small
