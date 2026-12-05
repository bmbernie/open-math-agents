import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B25 : Matrix 7 := Erd23Core.matrix 7 0x88b

def tags25_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (0, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags25_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (3, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 5, 6]), (0, [1, 2, 3]), (1, [1, 4, 2]), (1, [1, 5, 2]), (0, [1, 2, 6]), (1, [1, 4, 3]), (1, [1, 5, 3]), (0, [1, 3, 6]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 5, 6]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_25 : score29 B25 tags25_3 = (-3424574351099560995417533760000) := by
  decide +kernel

theorem value37_25 : score37 B25 tags25_3 = (-5770875889663880311558727654400) := by
  decide +kernel

theorem value48_25 : score48 B25 tags25_3 = (-3374448683975942402063498880000) := by
  decide +kernel

theorem value49_25 : score49 B25 tags25_2 = (-1539945070751477036920664160000) := by
  decide +kernel

theorem value51_25 : score51 B25 tags25_2 = (1000110595486073056884293472000) := by
  decide +kernel

end Erdos23Certificate89H7Small
