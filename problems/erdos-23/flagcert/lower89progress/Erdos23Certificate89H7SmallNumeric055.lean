import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B55 : Matrix 7 := Erd23Core.matrix 7 0x49b13

def tags55_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (1, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags55_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [3, 4, 0]), (0, [0, 3, 5]), (3, [6, 0, 3]), (0, [0, 4, 5]), (1, [0, 6, 4]), (1, [0, 6, 5]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 5, 4]), (0, [1, 4, 6]), (1, [1, 5, 6]), (3, [4, 2, 3]), (1, [2, 5, 3]), (1, [3, 6, 2]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 5, 6]), (1, [3, 4, 5]), (3, [3, 4, 6]), (1, [3, 6, 5]), (0, [4, 5, 6])]

theorem value29_55 : score29 B55 tags55_3 = (1892720181681372019546603756800) := by
  decide +kernel

theorem value37_55 : score37 B55 tags55_3 = (2412037028671119280051675084800) := by
  decide +kernel

theorem value48_55 : score48 B55 tags55_3 = (-685447948929108513493101187200) := by
  decide +kernel

theorem value49_55 : score49 B55 tags55_2 = (-93168170110890296263971360000) := by
  decide +kernel

theorem value51_55 : score51 B55 tags55_2 = (565107310854620666759713363200) := by
  decide +kernel

end Erdos23Certificate89H7Small
