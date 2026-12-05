import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B66 : Matrix 7 := Erd23Core.matrix 7 0x40473

def tags66_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags66_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [0, 2, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 4, 3]), (1, [0, 5, 3]), (1, [3, 6, 0]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 5, 6]), (3, [3, 1, 2]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 3, 4]), (1, [1, 3, 5]), (3, [3, 1, 6]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [3, 2, 6]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 5, 6]), (0, [3, 4, 5]), (1, [3, 6, 4]), (1, [3, 6, 5]), (0, [4, 5, 6])]

theorem value29_66 : score29 B66 tags66_3 = (406156564918313044072132896000) := by
  decide +kernel

theorem value37_66 : score37 B66 tags66_3 = (-3595711437885415116479067964800) := by
  decide +kernel

theorem value48_66 : score48 B66 tags66_3 = (-314302408559858035209015446400) := by
  decide +kernel

theorem value49_66 : score49 B66 tags66_2 = (1778605589226874147677386064000) := by
  decide +kernel

theorem value51_66 : score51 B66 tags66_2 = (22090275217732614886461283200) := by
  decide +kernel

end Erdos23Certificate89H7Small
