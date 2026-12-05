import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B96 : Matrix 7 := Erd23Core.matrix 7 0x319b3

def tags96_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (1, [1, 6]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags96_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 5, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (3, [6, 1, 2]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (3, [1, 4, 5]), (3, [1, 4, 6]), (3, [1, 5, 6]), (3, [2, 3, 4]), (3, [2, 3, 5]), (3, [2, 3, 6]), (3, [2, 4, 5]), (3, [2, 4, 6]), (3, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_96 : score29 B96 tags96_3 = (0) := by
  decide +kernel

theorem value37_96 : score37 B96 tags96_3 = (0) := by
  decide +kernel

theorem value48_96 : score48 B96 tags96_3 = (4740652222945989363785505888000) := by
  decide +kernel

theorem value49_96 : score49 B96 tags96_2 = (0) := by
  decide +kernel

theorem value51_96 : score51 B96 tags96_2 = (4532895608507479092088440000000) := by
  decide +kernel

end Erdos23Certificate89H7Small
