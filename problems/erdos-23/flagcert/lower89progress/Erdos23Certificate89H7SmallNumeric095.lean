import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B95 : Matrix 7 := Erd23Core.matrix 7 0x119b3

def tags95_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (1, [1, 6]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags95_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (1, [0, 2, 6]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 5, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (1, [1, 6, 2]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (3, [1, 4, 5]), (3, [1, 4, 6]), (3, [1, 5, 6]), (3, [2, 3, 4]), (3, [2, 3, 5]), (1, [2, 3, 6]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_95 : score29 B95 tags95_3 = (483721187902224768995429145600) := by
  decide +kernel

theorem value37_95 : score37 B95 tags95_3 = (-502354103162008500581492160000) := by
  decide +kernel

theorem value48_95 : score48 B95 tags95_3 = (-1893898610815112109805149907200) := by
  decide +kernel

theorem value49_95 : score49 B95 tags95_2 = (1794042441003858670721349792000) := by
  decide +kernel

theorem value51_95 : score51 B95 tags95_2 = (1482829547579420091338464531200) := by
  decide +kernel

end Erdos23Certificate89H7Small
