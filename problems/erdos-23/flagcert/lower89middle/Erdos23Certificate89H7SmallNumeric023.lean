import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B23 : Matrix 7 := Erd23Core.matrix 7 0x10084b

def tags23_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (1, [5, 6])]

def tags23_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (3, [0, 2, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (3, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 4, 5]), (1, [0, 4, 6]), (1, [5, 6, 0]), (0, [1, 2, 3]), (0, [1, 2, 4]), (1, [1, 5, 2]), (0, [1, 2, 6]), (0, [1, 3, 4]), (1, [1, 5, 3]), (0, [1, 3, 6]), (1, [1, 5, 4]), (0, [1, 4, 6]), (3, [5, 1, 6]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 4, 5]), (0, [2, 4, 6]), (1, [5, 6, 2]), (0, [3, 4, 5]), (0, [3, 4, 6]), (1, [5, 6, 3]), (1, [5, 6, 4])]

theorem value29_23 : score29 B23 tags23_3 = (614424346780339930730923843200) := by
  decide +kernel

theorem value37_23 : score37 B23 tags23_3 = (4298072538106325925331469884800) := by
  decide +kernel

theorem value48_23 : score48 B23 tags23_3 = (-612882173850858915884289763200) := by
  decide +kernel

theorem value49_23 : score49 B23 tags23_2 = (1561708943983772788603180320000) := by
  decide +kernel

theorem value51_23 : score51 B23 tags23_2 = (-658958954559633121302681696000) := by
  decide +kernel

end Erdos23Certificate89H7Small
