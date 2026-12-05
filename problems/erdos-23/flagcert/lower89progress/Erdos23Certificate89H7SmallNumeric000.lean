import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B0 : Matrix 7 := Erd23Core.matrix 7 0x0

def tags0_2 : List (RootTag 7) := [(0, [0, 1]), (0, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags0_3 : List (RootTag 7) := [(0, [0, 1, 2]), (0, [0, 1, 3]), (0, [0, 1, 4]), (0, [0, 1, 5]), (0, [0, 1, 6]), (0, [0, 2, 3]), (0, [0, 2, 4]), (0, [0, 2, 5]), (0, [0, 2, 6]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 5, 6]), (0, [1, 2, 3]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 5, 6]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_0 : score29 B0 tags0_3 = (0) := by
  decide +kernel

theorem value37_0 : score37 B0 tags0_3 = (0) := by
  decide +kernel

theorem value48_0 : score48 B0 tags0_3 = (5907689694480640010293929888000) := by
  decide +kernel

theorem value49_0 : score49 B0 tags0_2 = (0) := by
  decide +kernel

theorem value51_0 : score51 B0 tags0_2 = (0) := by
  decide +kernel

end Erdos23Certificate89H7Small
