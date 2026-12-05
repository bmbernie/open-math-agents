import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B57 : Matrix 7 := Erd23Core.matrix 7 0x109b13

def tags57_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (1, [5, 6])]

def tags57_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [0, 6, 3]), (0, [0, 4, 5]), (1, [0, 6, 4]), (3, [6, 0, 5]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (3, [3, 1, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 5, 4]), (0, [1, 4, 6]), (3, [5, 1, 6]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (3, [2, 4, 5]), (1, [2, 4, 6]), (3, [5, 2, 6]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [5, 6, 3]), (1, [5, 6, 4])]

theorem value29_57 : score29 B57 tags57_3 = (3153308805417567592954602259200) := by
  decide +kernel

theorem value37_57 : score37 B57 tags57_3 = (7944594998958788329095532041600) := by
  decide +kernel

theorem value48_57 : score48 B57 tags57_3 = (-3985935695516903264661500236800) := by
  decide +kernel

theorem value49_57 : score49 B57 tags57_2 = (742293835671138457671717984000) := by
  decide +kernel

theorem value51_57 : score51 B57 tags57_2 = (384977958134167689127638278400) := by
  decide +kernel

end Erdos23Certificate89H7Small
