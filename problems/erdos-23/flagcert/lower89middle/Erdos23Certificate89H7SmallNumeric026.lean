import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B26 : Matrix 7 := Erd23Core.matrix 7 0x2088b

def tags26_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags26_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (3, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 5, 6]), (0, [1, 2, 3]), (1, [1, 4, 2]), (1, [1, 5, 2]), (1, [2, 6, 1]), (1, [1, 4, 3]), (1, [1, 5, 3]), (0, [1, 3, 6]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 5, 6]), (0, [2, 3, 4]), (0, [2, 3, 5]), (1, [2, 6, 3]), (0, [2, 4, 5]), (1, [2, 6, 4]), (1, [2, 6, 5]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_26 : score29 B26 tags26_3 = (-633518642184641007832408694400) := by
  decide +kernel

theorem value37_26 : score37 B26 tags26_3 = (1922743349755618590486394416000) := by
  decide +kernel

theorem value48_26 : score48 B26 tags26_3 = (-619262838271701873187143004800) := by
  decide +kernel

theorem value49_26 : score49 B26 tags26_2 = (-473149535352928492954962528000) := by
  decide +kernel

theorem value51_26 : score51 B26 tags26_2 = (859080912908330165855172940800) := by
  decide +kernel

end Erdos23Certificate89H7Small
