import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B37 : Matrix 7 := Erd23Core.matrix 7 0x182113

def tags37_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [4, 5]), (1, [4, 6]), (1, [5, 6])]

def tags37_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (0, [0, 4, 5]), (1, [4, 6, 0]), (1, [5, 6, 0]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (0, [1, 4, 5]), (1, [4, 6, 1]), (1, [5, 6, 1]), (1, [2, 4, 3]), (1, [3, 5, 2]), (0, [2, 3, 6]), (1, [2, 4, 5]), (3, [4, 2, 6]), (1, [5, 6, 2]), (1, [3, 5, 4]), (1, [4, 6, 3]), (3, [5, 3, 6]), (3, [6, 4, 5])]

theorem value29_37 : score29 B37 tags37_3 = (-6153612362326451644813832256000) := by
  decide +kernel

theorem value37_37 : score37 B37 tags37_3 = (9371472889693341570346595145600) := by
  decide +kernel

theorem value48_37 : score48 B37 tags37_3 = (3544208754030225469266843811200) := by
  decide +kernel

theorem value49_37 : score49 B37 tags37_2 = (-392151588145384342460391360000) := by
  decide +kernel

theorem value51_37 : score51 B37 tags37_2 = (-1496667991511551446407604153600) := by
  decide +kernel

end Erdos23Certificate89H7Small
