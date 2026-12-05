import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B45 : Matrix 7 := Erd23Core.matrix 7 0x8713

def tags45_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags45_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [3, 4, 0]), (1, [0, 5, 3]), (1, [0, 6, 3]), (1, [0, 5, 4]), (1, [0, 6, 4]), (3, [0, 5, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (3, [3, 1, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 5, 6]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (1, [2, 4, 5]), (1, [2, 4, 6]), (0, [2, 5, 6]), (1, [3, 4, 5]), (1, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_45 : score29 B45 tags45_3 = (674621929831370734835557689600) := by
  decide +kernel

theorem value37_45 : score37 B45 tags45_3 = (6537982615882448370861870633600) := by
  decide +kernel

theorem value48_45 : score48 B45 tags45_3 = (267243250658997863016899193600) := by
  decide +kernel

theorem value49_45 : score49 B45 tags45_2 = (669765406396875832644578208000) := by
  decide +kernel

theorem value51_45 : score51 B45 tags45_2 = (-973602175819259888379532454400) := by
  decide +kernel

end Erdos23Certificate89H7Small
