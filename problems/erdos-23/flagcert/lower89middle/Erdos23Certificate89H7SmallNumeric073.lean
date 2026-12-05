import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B73 : Matrix 7 := Erd23Core.matrix 7 0x82073

def tags73_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [4, 5]), (1, [4, 6]), (0, [5, 6])]

def tags73_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 4, 3]), (1, [3, 5, 0]), (0, [0, 3, 6]), (1, [0, 4, 5]), (3, [4, 0, 6]), (0, [0, 5, 6]), (3, [3, 1, 2]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (0, [1, 4, 5]), (1, [4, 6, 1]), (0, [1, 5, 6]), (1, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (0, [2, 4, 5]), (1, [4, 6, 2]), (0, [2, 5, 6]), (1, [3, 5, 4]), (1, [4, 6, 3]), (1, [3, 5, 6]), (1, [4, 6, 5])]

theorem value29_73 : score29 B73 tags73_3 = (-2274610773260036066109011049600) := by
  decide +kernel

theorem value37_73 : score37 B73 tags73_3 = (490032198314168576463301766400) := by
  decide +kernel

theorem value48_73 : score48 B73 tags73_3 = (761998575256432488408503731200) := by
  decide +kernel

theorem value49_73 : score49 B73 tags73_2 = (-997423992502159615780353120000) := by
  decide +kernel

theorem value51_73 : score51 B73 tags73_2 = (409239919838390372322691161600) := by
  decide +kernel

end Erdos23Certificate89H7Small
