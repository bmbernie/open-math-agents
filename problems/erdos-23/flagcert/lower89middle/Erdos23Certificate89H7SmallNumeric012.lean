import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B12 : Matrix 7 := Erd23Core.matrix 7 0x80861

def tags12_2 : List (RootTag 7) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (1, [4, 6]), (0, [5, 6])]

def tags12_3 : List (RootTag 7) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [2, 3, 0]), (1, [0, 4, 2]), (0, [0, 2, 5]), (0, [0, 2, 6]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [0, 4, 5]), (3, [4, 0, 6]), (0, [0, 5, 6]), (1, [2, 3, 1]), (0, [1, 2, 4]), (1, [1, 5, 2]), (0, [1, 2, 6]), (0, [1, 3, 4]), (1, [1, 5, 3]), (0, [1, 3, 6]), (1, [1, 5, 4]), (1, [4, 6, 1]), (1, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (0, [2, 4, 5]), (1, [4, 6, 2]), (0, [2, 5, 6]), (0, [3, 4, 5]), (1, [4, 6, 3]), (0, [3, 5, 6]), (1, [4, 6, 5])]

theorem value29_12 : score29 B12 tags12_3 = (-549377871611792701209301785600) := by
  decide +kernel

theorem value37_12 : score37 B12 tags12_3 = (-5412034325883229969026681532800) := by
  decide +kernel

theorem value48_12 : score48 B12 tags12_3 = (1064325964555999968013556534400) := by
  decide +kernel

theorem value49_12 : score49 B12 tags12_2 = (15589104694978808211194592000) := by
  decide +kernel

theorem value51_12 : score51 B12 tags12_2 = (-356677631403199516815149606400) := by
  decide +kernel

end Erdos23Certificate89H7Small
