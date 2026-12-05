import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B3 : Matrix 7 := Erd23Core.matrix 7 0x4021

def tags3_2 : List (RootTag 7) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags3_3 : List (RootTag 7) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [2, 3, 0]), (0, [0, 2, 4]), (0, [0, 2, 5]), (0, [0, 2, 6]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 5, 6]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [4, 5, 2]), (0, [2, 4, 6]), (0, [2, 5, 6]), (1, [4, 5, 3]), (0, [3, 4, 6]), (0, [3, 5, 6]), (1, [4, 5, 6])]

theorem value29_3 : score29 B3 tags3_3 = (0) := by
  decide +kernel

theorem value37_3 : score37 B3 tags3_3 = (6749834519605961861321020761600) := by
  decide +kernel

theorem value48_3 : score48 B3 tags3_3 = (-1766846204979917341709047449600) := by
  decide +kernel

theorem value49_3 : score49 B3 tags3_2 = (-1293798494783172270983295744000) := by
  decide +kernel

theorem value51_3 : score51 B3 tags3_2 = (0) := by
  decide +kernel

end Erdos23Certificate89H7Small
