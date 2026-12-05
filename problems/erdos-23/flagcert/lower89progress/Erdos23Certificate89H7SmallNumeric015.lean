import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B15 : Matrix 7 := Erd23Core.matrix 7 0xb

def tags15_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags15_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (3, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 5, 6]), (0, [1, 2, 3]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 5, 6]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_15 : score29 B15 tags15_3 = (0) := by
  decide +kernel

theorem value37_15 : score37 B15 tags15_3 = (19066715587936819893429205574400) := by
  decide +kernel

theorem value48_15 : score48 B15 tags15_3 = (1918945246244032682214697065600) := by
  decide +kernel

theorem value49_15 : score49 B15 tags15_2 = (-878396267439133667434991088000) := by
  decide +kernel

theorem value51_15 : score51 B15 tags15_2 = (593941605027620507492436201600) := by
  decide +kernel

end Erdos23Certificate89H7Small
