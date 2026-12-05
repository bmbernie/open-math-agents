import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B48 : Matrix 7 := Erd23Core.matrix 7 0x100713

def tags48_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (1, [5, 6])]

def tags48_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (1, [0, 5, 4]), (0, [0, 4, 6]), (3, [5, 0, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (3, [3, 1, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (0, [1, 4, 5]), (0, [1, 4, 6]), (1, [5, 6, 1]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [5, 6, 2]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [5, 6, 3]), (1, [5, 6, 4])]

theorem value29_48 : score29 B48 tags48_3 = (582294787049009174106134044800) := by
  decide +kernel

theorem value37_48 : score37 B48 tags48_3 = (-669285467868656232585539856000) := by
  decide +kernel

theorem value48_48 : score48 B48 tags48_3 = (365251955056177348555166601600) := by
  decide +kernel

theorem value49_48 : score49 B48 tags48_2 = (503286694411793857594389360000) := by
  decide +kernel

theorem value51_48 : score51 B48 tags48_2 = (-540509981686145711803941840000) := by
  decide +kernel

end Erdos23Certificate89H7Small
