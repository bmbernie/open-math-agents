import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B72 : Matrix 7 := Erd23Core.matrix 7 0x2073

def tags72_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags72_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 4, 3]), (1, [3, 5, 0]), (0, [0, 3, 6]), (1, [0, 4, 5]), (1, [0, 4, 6]), (0, [0, 5, 6]), (3, [3, 1, 2]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 5, 6]), (1, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 5, 6]), (1, [3, 5, 4]), (0, [3, 4, 6]), (1, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_72 : score29 B72 tags72_3 = (-590836226940648093832639027200) := by
  decide +kernel

theorem value37_72 : score37 B72 tags72_3 = (5132131995979475467207556313600) := by
  decide +kernel

theorem value48_72 : score48 B72 tags72_3 = (296423438486109761141608339200) := by
  decide +kernel

theorem value49_72 : score49 B72 tags72_2 = (-426360725829621279482230368000) := by
  decide +kernel

theorem value51_72 : score51 B72 tags72_2 = (577443093816453901093672876800) := by
  decide +kernel

end Erdos23Certificate89H7Small
