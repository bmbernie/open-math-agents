import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B89 : Matrix 7 := Erd23Core.matrix 7 0x9b3

def tags89_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags89_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 5, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (1, [1, 5, 2]), (0, [1, 2, 6]), (3, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 5, 6]), (3, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 4, 5]), (1, [2, 4, 6]), (0, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_89 : score29 B89 tags89_3 = (162049172027598700494941491200) := by
  decide +kernel

theorem value37_89 : score37 B89 tags89_3 = (3412625008005606236182952659200) := by
  decide +kernel

theorem value48_89 : score48 B89 tags89_3 = (-907443906822162795977832124800) := by
  decide +kernel

theorem value49_89 : score49 B89 tags89_2 = (392903245051801021719841968000) := by
  decide +kernel

theorem value51_89 : score51 B89 tags89_2 = (-64936648337304751222516963200) := by
  decide +kernel

end Erdos23Certificate89H7Small
