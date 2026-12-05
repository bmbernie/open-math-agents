import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B28 : Matrix 7 := Erd23Core.matrix 7 0x4108b

def tags28_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [2, 3]), (0, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags28_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [1, 0, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (3, [0, 2, 3]), (1, [0, 2, 4]), (3, [2, 0, 5]), (1, [0, 2, 6]), (1, [0, 3, 4]), (1, [0, 3, 5]), (3, [3, 0, 6]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 5, 6]), (0, [1, 2, 3]), (1, [1, 4, 2]), (1, [2, 5, 1]), (0, [1, 2, 6]), (1, [1, 4, 3]), (0, [1, 3, 5]), (1, [3, 6, 1]), (1, [1, 4, 5]), (1, [1, 4, 6]), (0, [1, 5, 6]), (0, [2, 3, 4]), (1, [2, 5, 3]), (1, [3, 6, 2]), (1, [2, 5, 4]), (0, [2, 4, 6]), (1, [2, 5, 6]), (0, [3, 4, 5]), (1, [3, 6, 4]), (1, [3, 6, 5]), (0, [4, 5, 6])]

theorem value29_28 : score29 B28 tags28_3 = (4550644438224659086665220560000) := by
  decide +kernel

theorem value37_28 : score37 B28 tags28_3 = (-6332774548271618845878652972800) := by
  decide +kernel

theorem value48_28 : score48 B28 tags28_3 = (1600459465711090902560740944000) := by
  decide +kernel

theorem value49_28 : score49 B28 tags28_2 = (164886936144047866573680240000) := by
  decide +kernel

theorem value51_28 : score51 B28 tags28_2 = (178758525470757635666058364800) := by
  decide +kernel

end Erdos23Certificate89H7Small
