import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B64 : Matrix 7 := Erd23Core.matrix 7 0x8473

def tags64_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags64_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [2, 0, 3]), (3, [0, 2, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 4, 3]), (1, [0, 5, 3]), (1, [0, 6, 3]), (3, [0, 4, 5]), (3, [0, 4, 6]), (3, [0, 5, 6]), (3, [3, 1, 2]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 3, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_64 : score29 B64 tags64_3 = (271949458313858446381319136000) := by
  decide +kernel

theorem value37_64 : score37 B64 tags64_3 = (8140917469133135313637430112000) := by
  decide +kernel

theorem value48_64 : score48 B64 tags64_3 = (-361540902846692433882455222400) := by
  decide +kernel

theorem value49_64 : score49 B64 tags64_2 = (602738191311767801736725664000) := by
  decide +kernel

theorem value51_64 : score51 B64 tags64_2 = (-691122337913923600559638579200) := by
  decide +kernel

end Erdos23Certificate89H7Small
