import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B46 : Matrix 7 := Erd23Core.matrix 7 0x10713

def tags46_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags46_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (1, [0, 5, 4]), (0, [0, 4, 6]), (1, [0, 5, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [1, 6, 2]), (3, [3, 1, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (0, [1, 4, 5]), (1, [1, 6, 4]), (1, [1, 6, 5]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (1, [2, 4, 5]), (1, [2, 4, 6]), (0, [2, 5, 6]), (1, [3, 4, 5]), (1, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_46 : score29 B46 tags46_3 = (25712583628479413679588960000) := by
  decide +kernel

theorem value37_46 : score37 B46 tags46_3 = (3561814673124411597657324422400) := by
  decide +kernel

theorem value48_46 : score48 B46 tags46_3 = (1396860221739739043392680220800) := by
  decide +kernel

theorem value49_46 : score49 B46 tags46_2 = (713825670052156370924099808000) := by
  decide +kernel

theorem value51_46 : score51 B46 tags46_2 = (211507817750897078867604825600) := by
  decide +kernel

end Erdos23Certificate89H7Small
