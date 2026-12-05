import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B40 : Matrix 7 := Erd23Core.matrix 7 0x36113

def tags40_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (1, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags40_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 5, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (3, [6, 1, 2]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (1, [4, 5, 1]), (1, [1, 6, 4]), (1, [1, 6, 5]), (1, [2, 4, 3]), (1, [3, 5, 2]), (1, [2, 6, 3]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 6, 5]), (3, [5, 3, 4]), (0, [3, 4, 6]), (1, [3, 5, 6]), (1, [4, 5, 6])]

theorem value29_40 : score29 B40 tags40_3 = (-3040474650690317340936970195200) := by
  decide +kernel

theorem value37_40 : score37 B40 tags40_3 = (-2309008498728996769375685414400) := by
  decide +kernel

theorem value48_40 : score48 B40 tags40_3 = (4347805592026724346021110361600) := by
  decide +kernel

theorem value49_40 : score49 B40 tags40_2 = (-2589400860414129249441972480000) := by
  decide +kernel

theorem value51_40 : score51 B40 tags40_2 = (-269302831454893045320106041600) := by
  decide +kernel

end Erdos23Certificate89H7Small
