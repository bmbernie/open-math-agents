import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B30 : Matrix 7 := Erd23Core.matrix 7 0x408b

def tags30_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags30_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [1, 0, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (3, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 5, 6]), (0, [1, 2, 3]), (1, [1, 4, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 4, 3]), (0, [1, 3, 5]), (0, [1, 3, 6]), (3, [4, 1, 5]), (1, [1, 4, 6]), (0, [1, 5, 6]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (1, [4, 5, 2]), (0, [2, 4, 6]), (0, [2, 5, 6]), (1, [4, 5, 3]), (0, [3, 4, 6]), (0, [3, 5, 6]), (1, [4, 5, 6])]

theorem value29_30 : score29 B30 tags30_3 = (-278307989616621319567925328000) := by
  decide +kernel

theorem value37_30 : score37 B30 tags30_3 = (2345716412576554737306084220800) := by
  decide +kernel

theorem value48_30 : score48 B30 tags30_3 = (-1043315004664060203969594624000) := by
  decide +kernel

theorem value49_30 : score49 B30 tags30_2 = (34823295502153969517684208000) := by
  decide +kernel

theorem value51_30 : score51 B30 tags30_2 = (264572549519112237047236099200) := by
  decide +kernel

end Erdos23Certificate89H7Small
