import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B7 : Matrix 7 := Erd23Core.matrix 7 0x8461

def tags7_2 : List (RootTag 7) := [(1, [0, 1]), (0, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags7_3 : List (RootTag 7) := [(1, [0, 1, 2]), (1, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [2, 3, 0]), (1, [0, 4, 2]), (1, [0, 5, 2]), (1, [0, 6, 2]), (1, [0, 4, 3]), (1, [0, 5, 3]), (1, [0, 6, 3]), (3, [0, 4, 5]), (3, [0, 4, 6]), (3, [0, 5, 6]), (1, [2, 3, 1]), (0, [1, 2, 4]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 3, 4]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 5, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_7 : score29 B7 tags7_3 = (0) := by
  decide +kernel

theorem value37_7 : score37 B7 tags7_3 = (-7505315786737748673951537772800) := by
  decide +kernel

theorem value48_7 : score48 B7 tags7_3 = (596177604202541018330924697600) := by
  decide +kernel

theorem value49_7 : score49 B7 tags7_2 = (1577621967403946300756555328000) := by
  decide +kernel

theorem value51_7 : score51 B7 tags7_2 = (-655079890506289383500856691200) := by
  decide +kernel

end Erdos23Certificate89H7Small
