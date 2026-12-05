import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B75 : Matrix 7 := Erd23Core.matrix 7 0x84073

def tags75_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [4, 5]), (1, [4, 6]), (0, [5, 6])]

def tags75_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (3, [4, 0, 5]), (3, [4, 0, 6]), (0, [0, 5, 6]), (3, [3, 1, 2]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 3, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [4, 5, 1]), (1, [4, 6, 1]), (0, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [4, 5, 2]), (1, [4, 6, 2]), (0, [2, 5, 6]), (1, [4, 5, 3]), (1, [4, 6, 3]), (0, [3, 5, 6]), (3, [4, 5, 6])]

theorem value29_75 : score29 B75 tags75_3 = (2977691983540088624723505715200) := by
  decide +kernel

theorem value37_75 : score37 B75 tags75_3 = (-950803440726761641975746067200) := by
  decide +kernel

theorem value48_75 : score48 B75 tags75_3 = (-3850831514688191013265549756800) := by
  decide +kernel

theorem value49_75 : score49 B75 tags75_2 = (175783467529277861940862560000) := by
  decide +kernel

theorem value51_75 : score51 B75 tags75_2 = (235267269434712575200049817600) := by
  decide +kernel

end Erdos23Certificate89H7Small
