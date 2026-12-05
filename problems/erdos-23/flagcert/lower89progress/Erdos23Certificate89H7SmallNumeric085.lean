import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B85 : Matrix 7 := Erd23Core.matrix 7 0x85b3

def tags85_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags85_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (0, [0, 3, 4]), (1, [0, 5, 3]), (1, [0, 6, 3]), (1, [0, 5, 4]), (1, [0, 6, 4]), (3, [0, 5, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (3, [1, 3, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 4, 5]), (1, [1, 4, 6]), (0, [1, 5, 6]), (3, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 4, 5]), (1, [2, 4, 6]), (0, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_85 : score29 B85 tags85_3 = (-884657665771498108819840896000) := by
  decide +kernel

theorem value37_85 : score37 B85 tags85_3 = (-2071924162632388478108785305600) := by
  decide +kernel

theorem value48_85 : score48 B85 tags85_3 = (-1682682179900800688691785827200) := by
  decide +kernel

theorem value49_85 : score49 B85 tags85_2 = (812223301269081857431842720000) := by
  decide +kernel

theorem value51_85 : score51 B85 tags85_2 = (-750348322778144463937728595200) := by
  decide +kernel

end Erdos23Certificate89H7Small
