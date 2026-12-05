import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B51 : Matrix 7 := Erd23Core.matrix 7 0x9b13

def tags51_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags51_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [0, 6, 3]), (0, [0, 4, 5]), (1, [0, 6, 4]), (1, [0, 6, 5]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (3, [3, 1, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 5, 4]), (0, [1, 4, 6]), (1, [1, 5, 6]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 5, 6]), (1, [3, 4, 5]), (1, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_51 : score29 B51 tags51_3 = (699491875204907883050974560000) := by
  decide +kernel

theorem value37_51 : score37 B51 tags51_3 = (-1111083929317249292894754988800) := by
  decide +kernel

theorem value48_51 : score48 B51 tags51_3 = (1137207957409222351258488960000) := by
  decide +kernel

theorem value49_51 : score49 B51 tags51_2 = (713365545788675549243291664000) := by
  decide +kernel

theorem value51_51 : score51 B51 tags51_2 = (386808441409773653673294460800) := by
  decide +kernel

end Erdos23Certificate89H7Small
