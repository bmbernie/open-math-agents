import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B100 : Matrix 7 := Erd23Core.matrix 7 0x825b3

def tags100_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [4, 5]), (1, [4, 6]), (0, [5, 6])]

def tags100_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (1, [0, 5, 4]), (1, [4, 6, 0]), (1, [0, 5, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 4, 5]), (3, [4, 1, 6]), (0, [1, 5, 6]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 4, 5]), (3, [4, 2, 6]), (0, [2, 5, 6]), (1, [3, 5, 4]), (1, [4, 6, 3]), (1, [3, 5, 6]), (1, [4, 6, 5])]

theorem value29_100 : score29 B100 tags100_3 = (1464247592174394871825318444800) := by
  decide +kernel

theorem value37_100 : score37 B100 tags100_3 = (3209543813310758417092282992000) := by
  decide +kernel

theorem value48_100 : score48 B100 tags100_3 = (-6755722766946630837179342476800) := by
  decide +kernel

theorem value49_100 : score49 B100 tags100_2 = (-1073084742176571781175700720000) := by
  decide +kernel

theorem value51_100 : score51 B100 tags100_2 = (1020389781662197358034501648000) := by
  decide +kernel

end Erdos23Certificate89H7Small
