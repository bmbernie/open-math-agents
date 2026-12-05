import Erdos23Certificate89H7SmallData29
import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H7SmallData51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def B90 : Matrix 7 := Erd23Core.matrix 7 0x109b3

def tags90_2 : List (RootTag 7) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (1, [1, 6]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [4, 5]), (0, [4, 6]), (0, [5, 6])]

def tags90_3 : List (RootTag 7) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (3, [2, 0, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 5, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (1, [1, 5, 2]), (1, [1, 6, 2]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (3, [1, 4, 5]), (3, [1, 4, 6]), (3, [1, 5, 6]), (3, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 4, 5]), (1, [2, 4, 6]), (0, [2, 5, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 5, 6]), (0, [4, 5, 6])]

theorem value29_90 : score29 B90 tags90_3 = (3747992304994639050309865027200) := by
  decide +kernel

theorem value37_90 : score37 B90 tags90_3 = (7368535004822500937603881305600) := by
  decide +kernel

theorem value48_90 : score48 B90 tags90_3 = (-2637316192550441470747199136000) := by
  decide +kernel

theorem value49_90 : score49 B90 tags90_2 = (793893314825656194330753264000) := by
  decide +kernel

theorem value51_90 : score51 B90 tags90_2 = (618427043216937577344841257600) := by
  decide +kernel

end Erdos23Certificate89H7Small
