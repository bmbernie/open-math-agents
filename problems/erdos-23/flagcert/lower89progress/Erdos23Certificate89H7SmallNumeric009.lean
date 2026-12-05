import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B9 : Matrix 7 := Erd23Core.matrix 7 0x20461

def tags9_2 : List (RootTag 7) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags9_3 : List (RootTag 7) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [2, 3, 0]), (1, [0, 4, 2]), (1, [0, 5, 2]), (1, [2, 6, 0]), (1, [0, 4, 3]), (1, [0, 5, 3]), (0, [0, 3, 6]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 5, 6]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (1, [2, 6, 1]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (0, [2, 4, 5]), (1, [2, 6, 4]), (1, [2, 6, 5]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_9 : score29 B9 tags9_3 = (0) := by
  decide +kernel

theorem value37_9 : score37 B9 tags9_3 = (-5194532214315857096198499600000) := by
  decide +kernel

theorem value48_9 : score48 B9 tags9_3 = (-4468174179478890681600902995200) := by
  decide +kernel

theorem value49_9 : score49 B9 tags9_2 = (-1361924371234364875050904560000) := by
  decide +kernel

theorem value51_9 : score51 B9 tags9_2 = (636159204140668268511565699200) := by
  decide +kernel

end Erdos23Certificate89H7Small
