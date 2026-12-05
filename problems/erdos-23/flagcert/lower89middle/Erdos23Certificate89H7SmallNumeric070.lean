import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B70 : Matrix 7 := Erd23Core.matrix 7 0x20873

def tags70_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags70_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [0, 4, 5]), (1, [0, 4, 6]), (0, [0, 5, 6]), (3, [3, 1, 2]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [2, 6, 1]), (1, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 5, 4]), (0, [1, 4, 6]), (1, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (0, [2, 4, 5]), (1, [2, 6, 4]), (1, [2, 6, 5]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_70 : score29 B70 tags70_3 = (224739718834462331380567948800) := by
  decide +kernel

theorem value37_70 : score37 B70 tags70_3 = (2581839086601794969411045337600) := by
  decide +kernel

theorem value48_70 : score48 B70 tags70_3 = (1384438679948184314801033702400) := by
  decide +kernel

theorem value49_70 : score49 B70 tags70_2 = (-335937626577089987388179472000) := by
  decide +kernel

theorem value51_70 : score51 B70 tags70_2 = (1018507588083758596922774121600) := by
  decide +kernel

end Erdos23Certificate89H7Small
