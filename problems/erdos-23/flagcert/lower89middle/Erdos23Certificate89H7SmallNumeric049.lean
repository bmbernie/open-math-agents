import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B49 : Matrix 7 := Erd23Core.matrix 7 0x110713

def tags49_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (1, [5, 6])]

def tags49_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (1, [0, 5, 4]), (0, [0, 4, 6]), (3, [5, 0, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [1, 6, 2]), (3, [3, 1, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (0, [1, 4, 5]), (1, [1, 6, 4]), (3, [6, 1, 5]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [5, 6, 2]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [5, 6, 3]), (1, [5, 6, 4])]

theorem value29_49 : score29 B49 tags49_3 = (682506673156217943157978022400) := by
  decide +kernel

theorem value37_49 : score37 B49 tags49_3 = (7543656989636623095524107824000) := by
  decide +kernel

theorem value48_49 : score48 B49 tags49_3 = (246772469647638797528259686400) := by
  decide +kernel

theorem value49_49 : score49 B49 tags49_2 = (391365550227252111658386624000) := by
  decide +kernel

theorem value51_49 : score51 B49 tags49_2 = (-411630721048957355587888646400) := by
  decide +kernel

end Erdos23Certificate89H7Small
