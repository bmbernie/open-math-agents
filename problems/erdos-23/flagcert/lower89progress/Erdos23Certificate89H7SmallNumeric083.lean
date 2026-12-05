import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B83 : Matrix 7 := Erd23Core.matrix 7 0x1001b3

def tags83_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (1, [5, 6])]

def tags83_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 4, 5]), (0, [0, 4, 6]), (1, [5, 6, 0]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (3, [1, 3, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 4, 5]), (1, [1, 4, 6]), (1, [5, 6, 1]), (3, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [5, 6, 2]), (0, [3, 4, 5]), (0, [3, 4, 6]), (1, [5, 6, 3]), (1, [5, 6, 4])]

theorem value29_83 : score29 B83 tags83_3 = (0) := by
  decide +kernel

theorem value37_83 : score37 B83 tags83_3 = (-1080226177472935354003004016000) := by
  decide +kernel

theorem value48_83 : score48 B83 tags83_3 = (898429163375251834539869779200) := by
  decide +kernel

theorem value49_83 : score49 B83 tags83_2 = (-143772306871550531241934944000) := by
  decide +kernel

theorem value51_83 : score51 B83 tags83_2 = (205399071593719031772573984000) := by
  decide +kernel

end Erdos23Certificate89H7Small
