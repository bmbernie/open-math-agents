import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B87 : Matrix 7 := Erd23Core.matrix 7 0x405b3

def tags87_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags87_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (0, [0, 3, 4]), (1, [0, 5, 3]), (1, [3, 6, 0]), (1, [0, 5, 4]), (0, [0, 4, 6]), (1, [0, 5, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (3, [1, 3, 4]), (1, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 4, 5]), (1, [1, 4, 6]), (0, [1, 5, 6]), (3, [2, 3, 4]), (1, [2, 3, 5]), (3, [3, 2, 6]), (1, [2, 4, 5]), (1, [2, 4, 6]), (0, [2, 5, 6]), (0, [3, 4, 5]), (1, [3, 6, 4]), (1, [3, 6, 5]), (0, [4, 5, 6])]

theorem value29_87 : score29 B87 tags87_3 = (662748323418193439233140364800) := by
  decide +kernel

theorem value37_87 : score37 B87 tags87_3 = (-300306239161885263736687104000) := by
  decide +kernel

theorem value48_87 : score48 B87 tags87_3 = (-924363832831663068770961974400) := by
  decide +kernel

theorem value49_87 : score49 B87 tags87_2 = (154714515873643130307952896000) := by
  decide +kernel

theorem value51_87 : score51 B87 tags87_2 = (1028455461234256925831166374400) := by
  decide +kernel

end Erdos23Certificate89H7Small
