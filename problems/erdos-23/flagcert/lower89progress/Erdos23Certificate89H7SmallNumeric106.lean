import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B106 : Matrix 7 := Erd23Core.matrix 7 0xce5b3

def tags106_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (1, [3, 5]), (1, [3, 6]), (1, [4, 5]), (1, [4, 6]), (0, [5, 6])]

def tags106_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (0, [0, 3, 4]), (3, [5, 0, 3]), (3, [6, 0, 3]), (3, [5, 0, 4]), (3, [6, 0, 4]), (3, [0, 5, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [3, 1, 6]), (3, [4, 1, 5]), (3, [4, 1, 6]), (0, [1, 5, 6]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [3, 2, 6]), (3, [4, 2, 5]), (3, [4, 2, 6]), (0, [2, 5, 6]), (3, [5, 3, 4]), (3, [6, 3, 4]), (3, [3, 5, 6]), (3, [4, 5, 6])]

theorem value29_106 : score29 B106 tags106_3 = (0) := by
  decide +kernel

theorem value37_106 : score37 B106 tags106_3 = (0) := by
  decide +kernel

theorem value48_106 : score48 B106 tags106_3 = (-961175974165944002969069952000) := by
  decide +kernel

theorem value49_106 : score49 B106 tags106_2 = (0) := by
  decide +kernel

theorem value51_106 : score51 B106 tags106_2 = (-3424854459761206425133488000000) := by
  decide +kernel

end Erdos23Certificate89H7Small
