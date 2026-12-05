import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B78 : Matrix 7 := Erd23Core.matrix 7 0xc873

def tags78_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags78_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 4, 3]), (0, [0, 3, 5]), (1, [0, 6, 3]), (3, [4, 0, 5]), (3, [0, 4, 6]), (1, [0, 6, 5]), (3, [3, 1, 2]), (0, [1, 2, 4]), (1, [1, 5, 2]), (0, [1, 2, 6]), (1, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (3, [5, 1, 4]), (0, [1, 4, 6]), (1, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [4, 5, 2]), (0, [2, 4, 6]), (0, [2, 5, 6]), (1, [4, 5, 3]), (0, [3, 4, 6]), (0, [3, 5, 6]), (1, [4, 5, 6])]

theorem value29_78 : score29 B78 tags78_3 = (5849462935616162095509091200) := by
  decide +kernel

theorem value37_78 : score37 B78 tags78_3 = (-3411738987331562997729326784000) := by
  decide +kernel

theorem value48_78 : score48 B78 tags78_3 = (-997845989171419185919476432000) := by
  decide +kernel

theorem value49_78 : score49 B78 tags78_2 = (231990240163667285084011920000) := by
  decide +kernel

theorem value51_78 : score51 B78 tags78_2 = (-874829059169005871168544028800) := by
  decide +kernel

end Erdos23Certificate89H7Small
