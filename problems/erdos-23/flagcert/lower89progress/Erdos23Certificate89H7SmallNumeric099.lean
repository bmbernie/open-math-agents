import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B99 : Matrix 7 := Erd23Core.matrix 7 0xa5b3

def tags99_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags99_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (1, [0, 5, 4]), (1, [0, 6, 4]), (3, [0, 5, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 4, 5]), (1, [1, 4, 6]), (0, [1, 5, 6]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 4, 5]), (1, [2, 4, 6]), (0, [2, 5, 6]), (1, [3, 5, 4]), (0, [3, 4, 6]), (1, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_99 : score29 B99 tags99_3 = (-137734713779324179448722176000) := by
  decide +kernel

theorem value37_99 : score37 B99 tags99_3 = (-724432900469507752357677427200) := by
  decide +kernel

theorem value48_99 : score48 B99 tags99_3 = (-565426662380099880269596579200) := by
  decide +kernel

theorem value49_99 : score49 B99 tags99_2 = (330790495691041098444336528000) := by
  decide +kernel

theorem value51_99 : score51 B99 tags99_2 = (-423388394865327759225256483200) := by
  decide +kernel

end Erdos23Certificate89H7Small
